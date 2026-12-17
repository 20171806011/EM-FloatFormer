# Q8/Q9: a prospective evidence-value certificate needs crossed truth

**Marginal calibration and a martingale-looking confidence update do not certify
where a read will help.** In an exact 120-record fixture, separately calibrated
old and late scores satisfy the unlabeled martingale check; the late score
raises displayed confidence on every record and improves pooled accuracy
by 10 percentage points and pooled Brier loss by 0.02. The very same log
and those very same pooled improvements admit **+30 or −10 percentage
points** of this frozen update's accuracy gain on the old-low-score group.
Its Brier improvement there can be +0.08 or −0.04. On the same named
low-to-high transition, the actual chance of the positive answer can move
up or down even though the displayed probability change is always up.
One independently joined **transition-cell truth count**, not \(120\) individual
labels and not one randomly acquired truth bit, resolves all of those
questions in this fixture.

## 1. Fixed archived observation contract

A held archive repeats the same pipeline on eligible records with one
binary target \(Y\). The old probability \(P\) is available before any
selection and the proposed probability \(Q\) is available after spending
the one already logged read. Each record uses its one observed report,
with no alternate unseen action, no extra adaptive read, and the same
frozen encoder and scoring rules. For retrospective validation the
scorer may know \((P,Q)\) pairs; a prospective per-record decision can use
\(P\) and already admissible group/context only, not the later \(Q\).
Group, threshold, cost, comparator and score must be fixed before truth
is examined. Conditioning on any coarser set of pre-read rows is also
allowed; score- or parent-specific questions should not be mixed after
results arrive.

Let \(w_{ij}\) be the observed count with \(P=p_i,Q=q_j\). Score slices can
include extra prespecified groups if the required truth margins are
independently known there. The scored domain below is just the registered
archive, not a future population, not an intervention on the physical
recordings, and not a performance guarantee for a new receiver. Let
\(x_{ij}\) be the count of \(Y=1\) in that transition cell. We consider a
privacy/coarsening contract in which row and column target totals
\(r_i,c_j\) are known exactly from a trusted score/label join, but the
individual target IDs and the cross-tabulation have not been released.
Perfect empirical score calibration is the special case
\(r_i=p_i\sum_j w_{ij}\) and \(c_j=q_j\sum_i w_{ij}\). If a real archive
only has estimated calibration, do not replace too-uncertain margins by
point equalities. An inconsistent set of totals is invalid, not evidence
for gain. A joined target per record already determines the cells.

All completions of the released information are precisely the integer
tables \(x\) in
\[
0\le x_{ij}\le w_{ij},\qquad
\sum_j x_{ij}=r_i,\quad \sum_i x_{ij}=c_j .
\]
Every such table is physically possible **within this abstract finite
target-label model** by assigning the indicated positive labels to actual
IDs in each cell; no unsupported IID assumption is needed. For exact
probability masses, use the same real-valued polytope. To model an
independently known cell total or other cellwise constraint, set bounds
\(\ell_{ij}\le x_{ij}\le u_{ij}\) instead of \([0,w_{ij}]\). A revealed
exact count uses \(\ell_{ij}=u_{ij}\).

For a specified weighted old-vs-new loss, write \(g_{ij}(y)\) for
\(L_{\rm old}(p_i,y)-L_{\rm new}(q_j,y)\), including any fixed weight and
denominator. **Positive** means improvement; for reported accuracy it
means new correctness minus old correctness. For Brier, \(L(p,y)=(p-y)^2\)
so improvement is old Brier loss minus new Brier loss. Then the object is
\[
  G(x)=G_0+\sum_{ij} d_{ij}x_{ij},\qquad
  G_0=\sum_{ij} w_{ij}g_{ij}(0),\quad
  d_{ij}=g_{ij}(1)-g_{ij}(0).
\]
An exact named transition's truth-induced probability update is
\(x_{ij}/w_{ij}-p_i\) when \(w_{ij}>0\), another affine functional.
The reported output change \(q_j-p_i\), chosen-bin counts and displayed
confidence are read directly from the unlabeled archive; they are not
the truth-induced changes.

## 2. Exact cycle criterion, boundaries, and control budget

### General law

Take any feasible table \(x\). Build the residual graph on old rows and
new columns. For cell \((i,j)\), use

- \(i\to j\) (increase) with capacity \(u_{ij}-x_{ij}>0\) and cost \(d_{ij}\);
- \(j\to i\) (decrease) with capacity \(x_{ij}-\ell_{ij}>0\) and cost \(-d_{ij}\).

Omit arcs with zero capacity. Then:

1. \(x\) minimizes \(G\) iff every residual directed cycle has nonnegative
   cost. Reverse costs for the maximum. Thus **the exact value of a
   specified \(G\) is identified iff every residual directed cycle costs
   zero**, at any chosen feasible \(x\).
2. \([\min G,\max G]\) gives sharp lower and upper bounds, both attained.
   For real masses every intermediate value is also attained by mixing.
   With integer counts one should not infer intermediate realizability
   just from those endpoints. For strict improvement over a predeclared
   read cost \(k\), require the independently verified lower endpoint
   \(>k\). When comparable worlds straddle the threshold, report the
   missing control rather than certification.
3. Verification need not trust a solver: an endpoint certificate consists
   of a feasible table plus vertex potentials \(\phi\) with
   \(c(a)+\phi(\mathrm{tail}(a))-\phi(\mathrm{head}(a))\ge0\) on every
   residual arc. For a maximum use reverse objective.

**Proof.** A feasible difference \(x'-x\) produces a nonnegative
balanced flow on the positive residual arcs: increased cells use their
forward arcs, decreased cells their backward arcs. At each vertex
marginal preservation is exactly flux balance. Following positive arcs
until returning to a vertex and cancelling the smallest edge transfer
on the cycle decomposes this circulation into directed cycles. Its
cost is \(G(x')-G(x)\). Conversely, a residual simple cycle with negative
cost changes \(G\) strictly by sending a sufficiently small positive
amount (one unit for integer bounds and integer x), preserving all
margins and capacities. Same argument for positive cost. Nonnegative
reduced arc costs imply nonnegative cycle costs by telescoping. If no
negative cycle exists, shortest distances from an added zero-cost super
source give appropriate potentials, since every arc satisfies the
shortest-distance inequality. For integer margins/bounds with an integer
feasible table, any optimal integer table has no negative residual cycle
and is also optimal over real values, so these endpoint certificates
remain sharp. This is the usual
[min-cost circulation optimality argument](https://courses.csail.mit.edu/6.854/18/Scribe/s9-minCostFlow/s9-minCostFlow.html),
applied to here-declared forecast-transition truth cells.

### Relative interior and a named audit

For the simpler undirected view, choose \(x\) in the relative interior
of the feasible real polytope and **first remove every edge already fixed
on that polytope** (including all audited and capacity-forced cells).
A nonfixed cell cannot sit on either finite capacity face at such an x:
otherwise the whole feasible polytope would lie on that face. Every
remaining cell has both residual arcs. Hence the equivalent condition
is that the alternating sum of \(d\) on every alternating support
cycle vanishes, or that on the active support
\(d_{ij}=\alpha_i+\beta_j\) for some row and column potentials.
To see the latter equivalence, assign \(\alpha,\beta\) along a spanning
forest, satisfying its edges; each chord's fundamental cycle forces
its edge, and the converse is immediate cancellation. For feasible
integer panels with integer constraints the endpoint argument above
still applies, even when no integer relative-interior point exists.
At an observed boundary solution, **do not** treat every displayed
transition as freely movable: use the directed residual graph, or by
optimization find which cells are forced in all remaining completions
and remove them before using a relative-interior criterion. For example,
a 2-by-2 panel with each capacity one and positive row totals \(2,0\)
has an apparent support cycle, but every cell is fixed without any audit.
Likewise a single audit may force many cells by saturation.

A useful sufficient plan for **recovering every cross cell** of an
otherwise freely varying support graph is to independently audit the exact
counts on all chords of a spanning forest. After fixing them, leaf
elimination determines the remaining forest edges from the two margins.
Let \(E,V,k\) count edges, vertices and connected components of this
unfixed support. At a strict-interior real witness the cycle rank
\(|E|-|V|+k\) is also the minimum number of scalar **exact cell counts**
needed in the worst case. For integer counts the same lower argument
requires a feasible witness with positive integer slack in both directions
on all active edges: answer any adaptive audit according to that witness;
with fewer audited distinct edges some undirected cycle remains, and
a hidden alternating one-unit transfer keeps all audited answers and
margins equal. Without such integer slack, the simple rank need not
be a lower bound for a particular audit path; use the residual criterion.
The rank is not a lower bound on arbitrary pooled linear controls, nor
on the number of counts needed for a specified gain. For a named gain,
audit cells that hit every nonzero-cost cycle, or choose a cheaper
certifiable plan by computing the endpoint range after plausible audited
values. The one-cell example in section 3 has exactly one degree of
freedom, so its minimum-certificate claim is exact.

A separate integer count in a cell means an independently justified
**population total on the registered finite frame**. A sampled truth
label may narrow a statistical interval; it is not all that information.
A sampling-based application would propagate justified simultaneous
bounds on the margins/cells into the endpoint optimization and report
the resulting error level. No audit is presumed to return a label
just because the receiver or the candidate requests one.

## 3. Complete 120-row falsification

Let \(p_L=9/20,p_H=11/20,q_L=7/20,q_H=13/20\).
Rows in the following matrices are \(L,H\) before the read and
columns \(L,H\) after it:
\[
w=\begin{pmatrix}40&20\\20&40\end{pmatrix},\qquad
x^{A}=\begin{pmatrix}8&19\\13&20\end{pmatrix},\qquad
x^{B}=\begin{pmatrix}20&7\\1&32\end{pmatrix}.
\]
The two worlds have the same raw score pair on each registered row,
same observed read budget, identical row-positive counts \(27,33\)
and column-positive counts \(21,39\), and both target labels occur
in every cell in **both** displayed worlds. These counts are exactly
separately calibrated. The check \(E[Q\mid P]=P\) holds using only w
(e.g. \((40\cdot7+20\cdot13)/(60\cdot20)=9/20\)).
The displayed binary confidence \(\max(s,1-s)\) rises from 0.55 to
0.65 on every record, and accuracy of the frozen thresholded forecasts
rises by 0.10 pooled. Old Brier loss minus new Brier loss is +0.02 pooled.

Write \(t=x_{LH}\), the number of positive targets among 20 old-low,
new-high records. Every possible table is
\[
x(t)=\begin{pmatrix}27-t&t\\t-6&39-t\end{pmatrix},
\qquad t\in\{6,\ldots,20\}.
\]
The old-low-score slice's frozen update has accuracy improvement
\((t-10)/30\) and Brier improvement \((t-11)/100\). Its high-score
complements are \((16-t)/30\) and \((15-t)/100\). The truth-implied signed
probability revision on precisely the low-to-high transition is
\((t-9)/20\); the stated model revision is always \(q_H-p_L=+0.20\).
Thus probability direction, correctness gain and Brier benefit require
different t thresholds even with exactly the same observations.

| Old-low score: per old-score slice unless noted | A (t=19) | B (t=7) | Exact feasible endpoints |
|---|---:|---:|---:|
| Actual low→high probability change (within the transition) | +0.50 | −0.10 | [−0.15, +0.55] |
| Frozen update accuracy gain | +0.30 | −0.10 | [−2/15, +1/3] |
| Frozen update Brier improvement | +0.08 | −0.04 | [−0.05, +0.09] |
| Bayes accuracy gain from having the raw extra binary report | +0.30 | 0 | [0, +1/3] |

The last row reoptimizes only the decision in the full cell knowledge of
each world. In B on this old-low slice, neither late outcome puts the
positive target above one half (one ties), so zero accuracy gain is all
a Bayes reader can earn; the frozen reader can still make it worse by
forcing a flip. A cannot be distinguished from B using all these released
marginals, even if they are exact. An **independent transmitted-label join
restricted to old-low, new-high records**, returning just that cell's
exact count of positive targets, fixes t and thus all statements above.
It can be requested after choosing it from the unlabeled transition
geometry, not after reading its favorable signs. In a genuinely fresh
deployment the eventual cell membership cannot be selected as a
pre-read feature.

### What strong sequential calibration would give

If instead one knows \(Q=E[Y\mid P,Q]\) on the common frame, then
\(x_{ij}=q_j w_{ij}\) for every populated cell. This is stronger than
\(Q=E[Y\mid Q]\) plus \(E[Q\mid P]=P\), and openly specifies the previously
unknown cross truth. With \(P=E[Y\mid P]\) the Brier gain is then
\[
E[(Y-P)^2-(Y-Q)^2\mid P]=E[(Q-P)^2\mid P]\ge0 .
\]
Expand the left-hand integrand as \((Q-P)^2+2(Y-Q)(Q-P)\) and condition.
Accuracy's conditional Bayes gain is
\(E[\max(Q,1-Q)\mid P]-\max(P,1-P)\ge0\) by the martingale and convexity.
This does not promise a favorable correctness outcome on each realized
record or each branch. In this example the sequentially calibrated
completion is t=13, compatible with exactly the same unlabeled scores.
The distinction between ordinary and cross-calibration is known
from [Strähl and Ziegel](https://arxiv.org/abs/1505.05314); the contribution
here is the sharp archive value/cycle and minimal control calculation
for the chosen observation, not a general new calibration principle.

## 4. Practical next check and what is not claimed

- If two individually calibrated forecasts use scores p and q separately
  to decide the same binary task, their **pooled** gains follow directly
  from the row/column marginal totals (d is a sum of a row and column
  effect). A gain selected by old score/parent, an action target or a
  named flip direction may not follow; test that objective on the residual
  graph. Do not use this example to discredit an already valid pooled
  difference. Conversely, even genuine pooled gains and agreement with
  the score-martingale cannot authenticate a proposed selective rollout.
- The [Q8 prospective support audit](https://github.com/20171806011/EM-FloatFormer/blob/f73a81190b5a129a46017775facb2aefe851198d/research/dec09_q8_prospective_support/README.md)
  has practical CTTC paired reports and independently joined TX truth,
  but lacks a verified new-capture pre-read feature export. Our no-go
  is not about an already complete CTTC adjudication; it applies if the
  benchmark shares only separate reliability totals or cannot make a
  cross-truth join for a requested subgroup. When there is existing
  joined truth, run the identified crossed-score table by held capture.
- The [M7 one-window policy evaluation](https://github.com/20171806011/EM-FloatFormer/blob/ab7da780e10fab97f15d0c0a8b38781ff4e8a41b/research/dec02_m7_math/README.md)
  gives actual two-action randomized verification and an identical-marginal
  gain reversal. Our result conditions on a fixed paired forecast archive
  with **one** realized added read, includes known whole score margins
  and unlabeled martingale, and gives an exact scalable criterion for
  the crossed truth needed to certify specific prospective objectives.
  Pairing in a passive log does not make a live action causal.
- In the [grouped independent-truth audit](https://github.com/20171806011/EM-FloatFormer/commit/d87b42f5f1729fdf68d88c9be38594a9b23c4cc9), randomized adjudication of
  disagreement returns a statistical release under fixed sampling;
  censoring can obstruct identification. Here no responding-source
  mechanism is assumed, and the failure can occur even when exact
  pooled truth counts really were delivered. The remedy prescribes the
  exact missing cross-aggregation, not a universal statistical confidence
  interval.
- A correct minimum-evidence request proves *what measurement would
  resolve a declared uncertainty*. Run a separate locked value prediction
  before it is measured: cost-adjusted accuracy gain, a proper loss
  change, and sign of a named calibrated transition are distinct targets.
  In a grouped real benchmark, compute those bounds on held parents with
  matching denominators, and order any independent audit by objective-
  sensitive cycles. Keep the scorer's row-level truths separate from
  both routing and post-read scoring rules.
- The 120-row example and small flow atlas are exact synthetic controls.
  There is no new RF recording, host score, causal effect, extrapolation
  to a new capture, or new theorem of generic network flow.

## Reproduce and formalized scope

    python3 -B verify.py | cmp - exact-check.txt
    lean --version
    lean --trust=0 -DwarningAsError=true ProspectiveValue.lean | cmp - lean-axioms.txt
    sha256sum -c SHA256SUMS

Sixteen Lean 4.19.0 declarations passed in the kernel. They cover arbitrary
2-by-2 equal-margin turns and their affine costs, telescoping an independently
certified balanced list of residual moves, exact count/score differences
and calibrated margins in the 120-row example, and the Brier loss
decomposition. The general graph decomposition, relative-interior,
forest-audit and finite-world interpretation above are written proofs,
not end-to-end Lean claims. The exact Python replay enumerates all 15 truth
tables for the 120-row example, directly scores corresponding binary
outcomes, and checks 139,968 endpoint/identification cases over a 2-by-3
bounded-capacity atlas against independent brute-force optima; it also
checks saturated cycles and all 64 audit subsets in a two-cycle graph.

