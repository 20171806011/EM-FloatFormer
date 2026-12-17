# A finite evidence–memory–write frontier under uncertain coherent support

## 1. Operational contract

There are $n$ named live tables. Each query reads one prescribed
table and returns exactly its displayed marginal. There is no shared
version pointer, writable actuator, old probe log, recomputing
decoder or second private store available to the later writer.
Guarded views, if used, must remain exactly unchanged. An atomic
write batch can overwrite at most $b$ live mutable tables; between
commits the displayed values must be jointly feasible under the true
physical support. All mutable views start at the same $a$ and
must finish at $c>a$, with $0<a<c<1$. There can be a finite
deadline and varying write slots. The intended update receipt, if
any, has already fixed these displayed endpoint values; mode
identification provides separate evidence about *how* the update
may safely occur. Equality of endpoint vectors does not reveal the
world.

In the uncertain-support model each world $\theta$ declares a
directed graph on the named tables. Its direct constraints are
$x_i\le x_j$ on each arc $i\to j$. Such unary constraints arise
from a precise volume of admissible joint laws: binary latent
variables must satisfy $X_i\le X_j$ almost surely along every
arc. The displayed numbers are $\Pr(X_i=1)$. Conversely numbers
satisfying the inequalities can all be realized on the stated
support: sample one uniform scalar $U$ and let
$X_i=\mathbf 1\{U\le x_i\}$. The statement follows also by
a finite mixture over the distinct thresholds. This joint
existence is all the semantics of intermediate views; they are not
claimed to be the final Bayes posterior before implementation
finishes. The $X_i$ here can encode protected feasible board states,
not live uncontrolled physical interventions.

For the quantitative probability results explicitly separate phases.
There are $h$ paid probe opportunities, padded if unused, at a
public clock. No live output can change and no data-dependent
timing is retained in this phase. A finite scratch buffer may
record all permitted replies; the construction only needs the
declared orientation signs and a public progress counter. Before
writing, keep one of $K$ continuation labels. All report evidence and
its addresses are then gone. An explicit **abort versus continue**
flag can halt safely without altering anything; $K$ counts the
labels *conditional on continuing*. If physically budgeted
together, reserve an extra symbol for abort. An independent
read-only seed is permitted, not a recording of the old observations.
There are enough subsequent write ticks for the constructed order
(one per part suffices). No new observations may arrive while
that schedule executes; this removes a hidden trusted side channel
through successful or rejected writes. Live queries are passive.
A controller may abort and be safe but not complete.

We distinguish:

* **Hard safety:** no unsafe displayed state for any physical world
  and any possible report transcript. A completion probability
  can be less than one because the agent knowingly abstains.
  With finite worlds of positive prior and finite possible
  receipts, after a transcript this is exactly safety in every
  world having positive conditional mass. In the writing phase
  the retained label may merge histories, so a single continuation
  must be safe in every world that can actually take that label.
* **Soft success:** probability that endpoints are reached and the
  entire displayed trajectory is safe in the actual world.
  Incorrect high-confidence guesses may be unsafe. This is a risk
  analysis, **not** permission to implement a wrong update when
  hard safety is required. We report both conditional best success
  and, when stated, expected or uniform-over-world success.

## 2. General common-controller rule: first crossings

Fix any set of plausible worlds, not necessarily a Cartesian set
of mode values. Let $G$ be the union of their directed arcs.
Intermediate coherence in every plausible world is precisely the
order inequalities of $G$. Let its strongly connected components
be the atoms, and keep the precedence arrows of the condensation
DAG. For a finite list of available slots $b_t$ there exists one
coherent revision for all plausible worlds if and only if the
atoms can be assigned times such that

1. every atom is assigned wholly to one tick;
2. an arc $i\to j$ implies that the atom containing $j$ is
   assigned **no later** than the atom containing $i$;
3. the sum of numbers of tables assigned to each tick is at most
   $b_t$.

This characterizes the deadline and hard peak, not merely an
unattached lower bound on a query family. In particular, absent a
time constraint, the exact minimum peak is the largest atom size
and total writes $n$ suffice.

**Lower bound for arbitrary intermediate values.** Pick a
threshold strictly between $a$ and $c$. For each table take
its **first** crossing. If $x_i\le x_j$ at each observed commit,
then when $i$ first crosses, $j$ has crossed by that tick.
Hence first-crossing times obey all precedence constraints,
including cycles which make the times equal. A table needs an
actual write on first crossing. This argument does not assume
the policy is monotone, has prechosen which rows to revise, or
ever guesses the complete world support. Even letting the
updater revisit earlier tentative values cannot defeat the
criterion.

**Construction.** Start all tables at $a$. At an assigned tick
set that entire batch directly to $c$. Every required order
inequality holds at every step; the global-law witness above
guarantees more than independence of the individual decoder
answers. Use the same schedule on the whole plausible set.
All intermediate values are bounded, all endpoints exact,
and all changes monotone. For known acyclic support, $b=1$
always suffices with a reverse topological order. The receipt
needed to choose such an order can nevertheless be indispensable
when its physical constraints are unknown.

## 3. On a forest the sufficient evidence is a separating cut

Let the possible worlds be the independent fair orientations of
the $m$ undirected edges of a known forest $T$. Every world is a
DAG. Revealing any subset of true orientation signs leaves
both orientations possible on each other edge. More generally
for any nonempty posterior possible-world set, define an
edge as ambiguous if both orientations still occur. The union of
world constraints has two arcs on each ambiguous edge and one
arc on each fixed edge. Its SCCs are **exactly** the components
formed by the ambiguous edges: bidirectional edges join
their endpoints, and the contracted graph is still a forest,
so there is no further directed cycle.

Define
$$
d_b(T)=\min\{|D|:\ D\subseteq E(T),\
               \text{every component of }T\setminus D
               \text{ has at most }b\text{ vertices}\}.
$$
Thus measuring a minimum cut of edge orientations suffices
for the hard batch limit; measuring fewer certifying edges
cannot suffice, regardless of which signs were obtained.
Using one sign per edge and a clock, a fixed such $D$ gives
a common map from orientation labels to reverse topological
orders. It keeps only the signs on the chosen cut, not all
possible measured relations. Orientations of edges within each
piece never need to be decided. The information resource grows
from the *budget on batch width*, not from a general request
to learn the whole mode.

**A structural computation.** Root each tree. At a vertex $v$
keep a table indexed by $s=1,\ldots,b$, the possible size
of the component containing $v$ that remains open toward
its parent. Its entry is the least cost of cut edges so far;
closed components already respect the size limit. Start with
size one and cost zero. Merge each child's table by either
keeping the edge (add sizes subject to $b$ and add costs),
or cutting it (add its edge cost and the minimum child's
entry, keep the parent's size). At the root take the minimum,
then sum across trees. Backtracking returns the cut itself.
This works also for nonnegative edge costs, takes $O(nb^2)$
scalar operations on a forest, and introduces no search over
encoders or policies. It is an edge-structured information
design criterion; replacing $T$ by only its degree sequence
or by summaries of isolated physical tests is insufficient.

## 4. Certified noisy receipts: exact probe/label/width frontier

A paid probe chooses an edge. With probability $\lambda$ it
returns that edge's true sign, otherwise an explicit erasure.
Every attempted read has an independent success coin with
the same $\lambda$, irrespective of the chosen edge. The
underlying signs are immutable; repeated erasures can be
retried. The channel is noisy but a nonerased return does
certify a direction. In this model the exact optimal hard-safe
completion probability is
$$
\boxed{
\Pr[\operatorname{Bin}(h,\lambda)\ge d_b(T)]\,
           \min\{1,\ K/2^{d_b(T)}\}.}                 \tag{1}
$$
All probabilities count abstentions and incomplete attempts as
not completed. Binomial with $d_b=0$ means probability one,
assuming at least one continuation label. In (1) both optima
are reached by the same online controller.

**Why a fixed continuation covers few physical worlds.**
Freeze the independent seed. A deterministic accepted
trajectory specifies a first-crossing time on every table.
An edge with unequal first-crossing times can be safe only
under one direction. These edges form a cut $D$ of size at
least $d_b$: edges with equal crossing time stay within
components no larger than a legal batch. Even if the
trajectory has other unnecessary hazards, it is safe in
at most a fraction $2^{-d_b}$ of all orientations. A
$K$-label bank of trajectories covers at most a fraction
$\min(1,K/2^{d_b})$. This counting applies to adaptive
reports and arbitrary codecs: fixed label and seed define
the same writing phase, since its old interface contents
are common and no new receipts are supplied. The count
would fail if probe timings or protected outputs secretly
communicated more data.

**Why even a covered world needs evidence.** For a transcript
consistent with the true orientation, each edge not
certified by an unerased sign retains both possible orientations,
and its sign can be flipped without altering any received
reply, including the choices of future probes. A safe
acceptance must therefore have eliminated all ambiguities
on edges with unequal crossing times. At least $d_b$
nonerased reads are necessary on every successful transcript.
For a fixed covered world this event has probability at
most the binomial tail, even with early stopping or useless
duplicate probes (pad a public sequence of $h$ independent
coins). The support coverage bound is uniform conditional
on the chosen seed, and each covered world's tail bound is
uniform. Multiplying and averaging proves (1); taking the
two separate minima instead of their product would lose
a real joint constraint.

**Achievability.** Choose a fixed minimum cut $D$. Keep asking
for one of its still-uncertified signs, moving to the next
after each nonerasure; at least $d_b$ successful reads
completes the sign word on $D$. Preselect up to $K$ sign
patterns of length $d_b$, numbered by the continuation
labels. Accept only after fully certifying one of these
patterns. Write the components of $T\setminus D$ in the
reverse topological order determined by its label. Each
pattern has prior mass $2^{-d_b}$ and its certification
probability is the same. Every continuation is safe in
all the worlds mapped to its state, not just under a
confidence estimate. With an independent uniform permutation
of the shortlist shared by the writer, every true world
gets the same success probability (averaged over that seed).
Without such randomization a deterministic shortlisted
controller with $K<2^{d_b}$ need not serve every world.
When $\lambda=1$, guaranteed hard-safe completion becomes
exactly $h\ge d_b$ and $K\ge2^{d_b}$. If erasures are
instead adversarial but at most $e$ in total, $h=d_b+e$
is sufficient and necessary for guaranteed completion when
$d_b>0$, with the same full label requirement; for $d_b=0$
no probe is necessary. For truly random erasures with
$0<\lambda<1$ and $d_b>0$ no finite $h$ eliminates the
chance of abstaining.

## 5. Full-support noise: hard obstruction and exact soft resource

Now each edge has one immutable paid binary report, independently
flipping its orientation with probability $0<p<1/2$. Revisiting
the same edge cannot generate new information; it is never treated
as an independent read. A sequence of at most $h$ distinct
probes can be chosen adaptively. For any finite transcript and
every orientation of the original forest, its probability is
positive, even under the adaptive selection rules. Formal
reason: freeze a seed, then multiply strictly positive
conditional reply probabilities along the same lawful decision
path. Hence hard safety with $b$ below an original connected
component's size **cannot** accept any transcript, no matter
how many such measurements are made. Concentration of posterior
mass near one world is not removal of the other worlds'
support.

Under the separately stated **soft** criterion, there is an
exact optimization after any transcript. Write $\rho_e$ for the
posterior probability of the more likely orientation for edge
$e$. The posterior remains a product: once chosen addresses and
their replies are fixed, the deterministic next-address choices
add no further likelihood factors. This is true for other
independent edge observation models and independent priors
as well. Then the best probability of safe completion from
that transcript is
$$
\max_{D:\ {\rm comp}(T\setminus D)\le b}\ \prod_{e\in D}\rho_e .
                                                        \tag{2}
$$
Necessity: extract any trajectory's first-crossing constraints.
The cut contains at least one direction requirement for each
edge it separates, and probability that all those signs are
right is at most the product shown by posterior independence.
A trajectory whose hazard includes other failures only loses
probability. Sufficiency: choose a maximizing cut, guess each
of its directions by its posterior mode, contract the remaining
components, and order the batches accordingly. Because the
quotient is a forest, the guessed directions can all be
satisfied simultaneously. Equation (2) is the weighted tree
partition of §3 with costs $-\log\rho_e$; with rational
posteriors use exact products instead of real logarithms.

For the homogeneous fair prior/BSC model let $a=1-p$ and
$s=\min(h,d_b)$. A queried edge has $\rho_e=a$ and an unqueried
edge has $\rho_e=1/2$, regardless of its report sign. Every cut
uses at least $d_b$ directions, of which at most $h$ can be read.
For any transcript and any choices of addresses, its product
is thus at most $a^s2^{-(d_b-s)}$. Choose a minimum cut, read
exactly $s$ of its edges, and guess directions by the reported
signs and a fixed choice for the unqueried ones. This attains
the bound for every possible report transcript, conditional on
it before committing. The exact best expected success is
$$
\boxed{(1-p)^s\,2^{-(d_b-s)}}.                         \tag{3}
$$
With independent fair guesses for unqueried directions it is
also attainable uniformly over actual orientations
(probability over noise and the shared seed). No technique
based on adaptively allocating the fixed one-look meter can
raise this frontier. This statement does not generalize to
fresher repeated reports, feedback that changes the latent
world, or correlated orientations without further work.

**Sharp memory threshold for (3).** Achieving (3) requires
exactly at least $2^s$ continuation labels. The above
construction encodes the $s$ paid signs. To prove necessity,
fix a seed achieving the optimal expectation. Since every
transcript has positive probability and the conditional
upper bound is (3), it must be attained at each transcript.
Strict $1/2<a<1$ implies each attaining trajectory separates
exactly $d_b$ edges, and exactly $s$ measured ones occur
among them with correctly chosen posterior modes.

If $h<d_b$, it must measure $h$ distinct edges and obey
all their reported signs. Two report words with the
first differing sign at the same previously fixed probe
cannot share a continuation label: that trajectory would
need opposite order on that edge. All $2^h$ report words
are possible, even for adaptive probing. If $h\ge d_b$,
each successful label prescribes $d_b$ observed posterior
modes on particular edges. Presample every report before
probes (independent fair signs under the prior). A particular
label's required report signs are compatible with no more
than a $2^{-d_b}$ fraction of these arrays. Its set of
attaining transcripts is a subset of this event, even if
which addresses were actually read varies. At least $2^{d_b}$
labels cover the whole report distribution. Conditioning
on an independent randomized seed preserves the same
necessity. Below that memory threshold we do not assert a
closed-form soft optimum for arbitrary codebooks; in contrast,
(1) is the full joint frontier for the erasure-certified model.

## 6. Strictly positive Bayes endpoints with a protected interface

One might object that $a\mathbf 1,c\mathbf1$ lie on the
boundary of an order polytope. A genuine positive-likelihood
endpoint revision gives the same resource obstruction
with a natural separate total-write boundary.

For every oriented edge $i\to j$, introduce a named protected
binary indicator $G_e=\mathbf 1\{X_i=1,X_j=0\}$. Its
definition is part of the world-dependent support relation
between the same labeled variables $X,G$; the protected
table always answers $\Pr(G_e=1)$. The mutable tables
answer $\Pr(X_i=1)$. Require all protected values to stay
equal to a fixed $\kappa>0$. For unary values $u_i,u_j$,
the edge law must assign, in order $00,01,10,11$,
$$
(1-u_j-\kappa,\ u_j-u_i+\kappa,\ \kappa,\ u_i-\kappa).
$$
It is feasible iff the four numbers are nonnegative. Root
the forest; any collection of such feasible edge laws with
the given unary marginals glues by taking a root law and
conditionally attaching each child. For zero-mass conditioning
events choose any kernel; the positive examples below do
not need this convention. Conversely feasible global laws
have the same pair table condition by the protected definition.

Choose $\kappa<a<c<1-\kappa$ and $c-a>\kappa$.
At the old and new constant displayed vectors all these
edge laws are strictly positive and symmetric between
the $01$ and $10$ cells. The tree-product joint laws $p,q$
on $X$ at those endpoints do **not** depend on $\theta$.
Extending with the declared $G$ gives positive probabilities
over the permitted support in each world. A single strictly
noisy binary observation can set the revision: take an
output $R=+$ with conditional probability
$$
L_+(x)=\gamma\,q(x)/p(x)
$$
where $\gamma>0$ is small enough that this lies in $(0,1)$
everywhere. Then $R=+$ has common probability $\gamma$,
has posterior $q$ in every world, and leaves all protected
tables at $\kappa$. This revision receipt cannot identify
the world. Additional paid orientation evidence is exactly
that of §§4–5 (take it independent of $X,R$ conditional on
the orientation). The old record, required endpoint and
actual noise kernel have the same announced values in all
worlds.

Give the writer **at most $n$ total mutable table writes**.
Since every mutable table has a distinct endpoint, it must
be written exactly once if it completes. Every intermediate
unary value is therefore either $a$ or $c$. On those two
levels the inequality $u_i-u_j\le\kappa$ is precisely
$u_i\le u_j$: a wrong relative update order makes one edge
cell negative. Correctly ordered frames, including simultaneous
writes, can be glued to positive joint probabilities using
the pair construction. Thus the full plan/evidence/memory
separation, including the impossibility of a small hard
writer financed by uncertified noise, survives for positive
Bayesian endpoints. This is not the same as saying atomic
synchronization is necessary under unlimited detour writes.
With slack $\kappa>0$ and arbitrary extra writes, rotate
small increments to keep all tables within $\kappa$ until
the final view is reached; that is a different time/total
budget.

## 7. Nonlocal effect, and what transferred

Take two seven-vertex trees with the same degree sequence
$(1,1,1,1,2,3,3)$. In one the degree-two node lies between
the two degree-three nodes; in the other it subdivides a
leaf edge adjoining a degree-three node. Independent fair
edge orientations give the same individual orientation test
statistics. At peak two, a piece can be a singleton or a
matched pair; the two maximum matchings have size two and
three, so $d_b$ is four and three respectively. With
$\lambda=2/3$, four certified-noise read opportunities and
eight continuation labels, (1) gives **$8/81$ versus
$16/27$**. Two one-look BSC reads at $p=1/4$ give soft
success **$9/64$ versus $9/32$**, with four continuation
labels. Knowing each support individually would allow
single-table commits with no such sensing requirement.
The coupling between the world-specific safe order, which
evidence separates it, and the number of possible retained
schedules is the new resource boundary.

This work carries over direct live-view consistency and
protected answers from the earlier selective-revision
theorem. It removes “coherent support known to the updater”
and does not compare two already-known footprint widths.
The union-SCC criterion holds for arbitrary plausible sets
of order constraints; the quantitative closed forms require
forest structure, the stated priors, separated phases, and
declared observation models. In a general graph, ambiguous
edges may have correlations or contraction cycles requiring
different evidence; arbitrary fresh BSC rereads are not
summarized by (3). We do not claim any hardware, RF data,
or empirical uncertainty-model validation. For orientation
on the geometry see [Stanley's order polytope](https://math.mit.edu/~rstan/pubs/pubfiles/66.pdf).
No novelty claim about that classical polytope, max-cover
counting, or tree dynamic programming in isolation.
