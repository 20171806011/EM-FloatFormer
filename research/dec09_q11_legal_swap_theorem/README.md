# Q11/Q12: certify which shortcuts a lawful swap audit rules out

**Result.** Full status preservation is necessary, but insufficient for
claiming that an observed output flip uses a particular physical field.
With exact Boolean comparison scores, a shortcut projection is ruled
out exactly by an **odd scored cycle in its projected graph**. A physically
lawful two-coordinate support without a single complete 2×2 can still
rule out every XOR-separable reader: use the parity around a longer
support cycle. Given a legal difference-only menu, the exact cost of
learning that interaction parity is a weighted terminal-pairing problem
(a minimum T-join). A missing bridge between two odd parts blocks the
claim however often existing controls are repeated.

## 1. Freeze the real input context, the foil and the scored operation

A vertex is one **valid complete input cell**: physical coordinates,
all status fields, and relevant visible context (prompt, lawful history
or reset mode, and seed convention). Work only within strata of identical
**full** predeclared nonphysical status/metadata. The two compared endpoints
must both be attainable under the same independently specified physical
replacement contract. A domain that certifies “same accepted-update bit”
does not necessarily certify one that freezes the other flags and
alpha/mode bytes, or a different intervention class. Use the intersection
of binding preservation constraints **for the endpoint comparison at
hand**, and include retained visible nuisances in the named foil.
There is no permission to splice physically impossible fields.

In one comparison, the frozen, deterministic, typed Boolean output is
\(y(x)\). A valid swap of cost \(w\ge0\) returns just
\(d(x,x')=y(x)\oplus y(x')\) to the audit. Exact typed endpoint answers
and the known truth convention suffice to compute this; one pooled
accuracy, an unscored output, an invalid packet, or model guesswork about
the label do not. Lack of a typed answer is **missing evidence**, never
an observed zero difference. A comparison may run in the one
independently permitted physical direction; its observed XOR equation is
symmetric in the later analysis but this grants no new physical
intervention. Contextful state changes and stochastic emissions require
a separate protocol; differences across independent guesses are not
stable logical equalities. Endpoint-scoring budgets are treated below,
not made free.

The pinned [Stage 10 archive audit](https://github.com/20171806011/EM-FloatFormer/commit/4de215cb4fa461aedec3ce6b8e84b3edea78d9f0)
found **58/256** both-status-byte-preserving Gate 1 swaps, rather than
256/256 just holding the acceptance bit. This is an earlier archived
scope result, not recomputed here. Those 58 do not on that basis
hold *all other exposed coordinates* or identify a specific field effect.
Prior [matched Q11 ablation theory](https://github.com/20171806011/EM-FloatFormer/commit/05be589c2e339798bb27eefc0a9903d75dba088c)
showed why one full block swap is not proof and estimated a matched
factorial's identified contrasts. We ask which claims are forced
**without the factorial**, using only the available physical menu.

## 2. Exact falsifier for a named shortcut

Let \(\pi(x)\) be the entire allowed view of a foil (e.g. all visible
fields other than the target coordinate, **including** context/status).
The foil is any \(h(x)=g(\pi(x))\), with unrestricted \(g\) on projected
cells. Project each audited edge between its two \(\pi\)-values (multiple
edges and loops are allowed) and label it by the scored \(d\).
There exists a foil agreeing with **all observed XORs** iff every
closed walk has XOR zero:

- In a compatible foil, the projected vertex bits telescope around
  a walk. In particular a self-loop must carry zero, and two parallel
  observations of the same endpoints must agree.
- Conversely assign a root bit per connected component of the projected
  graph. Choose each projected bit by propagating the path parity from
  that root. If every closed walk has XOR zero, path choice does not
  matter and every scored edge is reproduced. Arbitrarily extend to
  other legal inputs.

The minimum already-scored weighted refutation is the cheapest **odd
cycle** (include a loop or a pair of parallel edges when applicable).
Any odd closed walk contains an odd elementary cycle. This is the
classical [signed balance](https://doi.org/10.1307/mmj/1028989917)
criterion applied to a *projection of authorized comparisons*. Neither a
cycle found post hoc nor an edge available in a graph is a pre-certified
held experiment; independent receipts must establish reachability and
each label before physical attribution.

Status-only is the special case collapsing every cell in a fixed
full-status stratum; any valid nonzero delta contradicts it. But a
nonzero delta between cells whose **wrong block also moves** need not
contradict a wrong-coordinate foil: a graph with one ordinary projected
non-loop edge admits either label. An opposite-looking contrast on
partial status may be only a status shortcut on the omitted flags.
And if, over the whole legal support, the putative target is a function
of the remaining fields (e.g. logical old/safe copies always coincide),
every output can be written as a foil \(g(\pi(x))\). Even scoring every
valid cell then cannot establish which copy was used. The result
otherwise rejects a class of output functions; it does not identify
which implementation, attention pattern or internal calculation ran.

## 3. A sparse-support interaction certificate, and exactly how many swaps it costs

In a fixed context take two physical blocks \(U,V\) and a lawful subset
of their combinations \(E\subseteq U\times V\). View a **cell** as an
edge of the bipartite support graph on \(U\sqcup V\).
The precisely stated noninteraction null is
\[
 y(u,v)=f(u)\oplus g(v)
\]
in this context. This contains status-only, U-only and V-only readers.
It is an XOR-additivity property of Boolean actions, not a claim about
arithmetic ANOVA or mutual information; a function genuinely consulting
both fields may still be XOR-separable. The signed balance argument on
the **support graph** says that the null holds iff the XOR of \(y\)
on every support cycle vanishes. A rectangle is just one possible cycle.
A six-cycle with no rectangles can have an odd XOR. For a menu of
single-axis swaps, the same null can be checked directly by projecting
U-changing swaps onto the U graph and V-changing swaps onto the V graph:
the null potentials must satisfy both signed graphs. If a swap changes
both coordinates, these two isolated projected tests must not be applied
to it as if one coordinate were held fixed.

To **identify a specified interaction parity**, let \(T\) be the cells
from the chosen support cycle, now regarded as **vertices in the legal
swap graph** \(G\). They are not the vertices \(U\sqcup V\) of the support
graph. More generally take any terminal set \(T\) of valid cells.
The exact worst-case cost to determine \(\oplus_{x\in T}y(x)\) from
difference-only audits is the minimum **T-join** price: an edge subset
of \(G\) whose odd-degree vertices are exactly \(T\), with infinity
when no such set exists.

- If the scored-edge components are all even in their intersection
  with \(T\), pair their terminals and take paths. XOR the edge scores
  along the paths; only the paired endpoints survive. Edges with even
  usage can be deleted, so a cost-minimal scoring plan can be the
  resulting edge subset itself.
- If an observed component has odd intersection, flip all its output
  bits. Every scored difference stays identical, yet the target parity
  reverses. No amount of rechecking the same components helps.
  This also proves the fixed-cost lower bound for a zero-error
  adaptive policy: on the all-zero output's path the unobserved
  component flip would give exactly the same transcript.
- By decomposing any T-join into paths between odd vertices (and
  discarding cycles), and conversely taking paths for any pairing and
  cancelling even edges, the optimum is the minimum perfect matching
  cost between terminals with shortest-path prices in each connected
  component. This uses the classical [T-join construction](https://research.ibm.com/publications/matching-euler-tours-and-the-chinese-postman),
  not a new matching algorithm.

Thus, for a **specified** nonzero support-cycle parity the missing
contrast must resolve the **odd terminal counts** across lawful compare
components. An even-even contrast inside other regions cannot replace
that bridge. Give already available, valid difference edges zero additional
cost to choose the cheapest new work. To decide the **whole** XOR-additivity question for every
possible host output, the full menu suffices exactly when this
even-component condition holds for a basis of support cycles
(equivalently all). If any cycle fails the condition, the all-zero
additive response and the hidden component flip are indistinguishable
while the latter is nonadditive. A nonzero tested parity is a falsifier,
not a proof that all other output behavior matches the physical oracle.

**If both endpoints are independently scored as absolute answers,**
the budget changes: for an unrestricted host every otherwise
unanchored terminal's value must be covered by a tested endpoint.
The exact cost is the cheapest permitted edges covering those terminals.
No separate absolute anchor or independently known response is assumed
in the difference-only minimum above. The budgets are costs of the
registered scoring operations, not instrument time, statistical power,
or the price of validating physical truth.

## 4. A lawful, constant-energy counterexample and one decisive bridge

Keep an absolute calibrated phase reference and two orthogonal coherent
pilot coordinates. Let a controlled scheduler expose settings
\(u,v\in\{0,\ldots,m-1\}\), \(m\ge3\), with only \(v=u\) or
\(v=u+1\bmod m\) admitted, e.g. an index-linked pilot bank with two
registered offsets. These are the physical protocol's reachable cells,
not a weighted subsample of a hidden factorial. Use the exact unit
phasor \(z(t)=(1-t^2+2it)/(1+t^2)\).
Set \(t_u=(2u+1)/(4m+4)\), \(s_v=(2v+2)/(4m+4)\), and transmit
three orthogonal length-four Walsh modes with coefficients
\(1,z(t_u),z(s_v)\). Each record has the same reference and energy 12;
exact coherent projections recover both signed quadratures. The
synthetic metadata, including the full status tuple, is fixed outside
the two pilot controls. Matching energy alone would **not** suffice
to qualify that argument on real hardware with extra gate logic.

The task asks whether the first pilot quadrature is larger:
\(\operatorname{Im}z(t_u)>\operatorname{Im}z(s_v)\).
The quadrature is strictly increasing for \(0<t<1\). The answer
is strict on every allowed cell, with exactly **one** true cell,
\((m-1,0)\). Every row of the support has two neighbors, and two distinct
rows share at most one neighbor, so no legal 2×2 exists. The support
is a \(2m\)-cycle; its true-answer XOR is one.

- Two unit-cost single-axis swaps adjacent to the unique true cell
  refute each of U-only and V-only (one changes U at fixed V, one changes
  V at fixed U). Any one single-axis comparison can still be produced
  by a reader of the moving coordinate. Even both such comparisons
  alone do not refute every XOR-separable reader.
- The full interaction parity needs exactly \(m\) unit-cost XOR-only
  swaps, fixed or adaptive: fewer than \(m\) cannot touch \(2m\)
  terminals. Pair each \((u,u)\) with \((u,u+1\bmod m)\), keeping U
  fixed. Their scores XOR to one. On projecting to V, this is an odd
  closed cycle built from one-coordinate swaps in *different* U
  contexts, not an imaginary 2×2.
- For \(m=3\), suppose the approved swap menu supplies two paths of
  three cells (cycle indices 0–1–2 and 3–4–5) and nothing else.
  Both components have three terminals. Their true interaction parity
  is unidentifiable from **all** such differences. Four swaps do cover
  the six absolute endpoints if that separate scoring operation is
  available. A **single legal new bridge** 2–3 (same full status and
  only the declared one pilot changes) restores the difference-based
  certificate \((0,1),(2,3),(4,5)\) at cost 3. Substituting a partially
  status-matched cross-mode packet for this bridge invalidates the
  certificate.

This constructed family deliberately asks about joint output behavior
even though no status or nuisance is changed. It is not a new Stage 10
capture, claim that held records realize those cells, detector
accuracy result, or evidence of an internal computation. For physical
evidence use, combine an appropriate foil rejection with the
independent actual task directions and typed correctness. A systematic
output error can also produce a nonzero interaction parity.

## Reproduce and distinction from earlier graph work

The prior [Q13 archived revision scope](https://github.com/20171806011/EM-FloatFormer/commit/b41d10d66e916ef27ea738e6067b14063635b5be)
and [release gate](https://github.com/20171806011/EM-FloatFormer/commit/7aade8e8b3adccfe2e1dfc23f2436b83f0cd2c26)
concern omitted, invalid or collateral fact edits. Here the question
is consistency with shortcut **factorizations** of fixed input contexts,
plus cost of a many-cell interaction when only lawful differences are
measured. The two-terminal special case is ordinary path-based
difference recovery, not the new multi-terminal cost statement.
This also differs from [redundant citations](https://github.com/20171806011/EM-FloatFormer/commit/c00ef7f81cf7e6bd3db3150d02debcff1145f959),
where physically removable alternatives can support the same answer.

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --version
lean --trust=0 -DwarningAsError=true LegalSwap.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

The exact CPU checker validates rational coherent projections and
constant energy, exhaustively compares small weighted T-joins with
shortest-path matching and arbitrary output countermodels, and checks
whether full comparison menus decide the entire additive class.
Lean 4.19 checked 13 declarations on projected deltas, telescoping,
component flips and target parities, the six-cell rectangle-free
interaction, the two-pair foil witnesses, the possible bridge, and
incomplete-status confounding. The general graph optimization,
physical support assumptions, and deployment interpretation are
written proofs/conditions; no `sorryAx`, held data, model runs or
new measurements.
