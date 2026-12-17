# Portable hard budgets with hidden conditional charges

Fix a finite horizon, finite physical modes I, integer nonnegative edge
charges, cap B, and a fixed given initial hidden law. The physical
kernel specifies possible triples (new mode, observed reply, charge)
given old mode and action. Modes must carry all future support/cost
dependence; history-dependent costs are allowed only after a sufficient
finite refinement. A random edge may charge differently on different
realizations of the same visible reply. Hard safety means no overspend
on any positive-probability path. The controller receives the current
reply but neither the mode nor realized charge as extra inputs; if a
charge is observable, include it in the reply. Settled live label count,
public phase, and ephemeral transition inputs are as in the serial
release eb308b050b158bf99ca422b70b8b2903be11559b. Finite hard-guarantee
randomness can be fixed, as in that release.

## Exact interface and controller compilation

For each reached label annotate v_i by the maximum spend among actual
world paths reaching that label in mode i, or bottom if none. B+1 is
an absorbing cap for overflowing reachable spends. For announced action
a and reply e define C_ae(i,j) as the maximum possible edge cost for
this mode pair and that reply, or bottom. Compute

    (T_ae v)_j = max_i (v_i + C_ae(i,j)),

with bottom absorbing for addition and overflow saturated. Initial
reachable modes start at 0. Incoming ports join coordinatewise by max.
Reject any transition whose reachable result exceeds B; a bottom
vector means the reply is impossible and needs no successor. Otherwise
all possible histories sharing the label and reply must enter the
same successor. A successor annotation may be any upper envelope of
its incoming vectors; unreachable configurations can be omitted.

Proof of exactness: for each i attaining a finite maximum, a path
attaining it exists by finiteness; each permitted edge from i is
possible after that path by the typed Markov assumption. Thus every
nonbottom summand is achievable and none is underestimated. The
remaining operations are distributivity of plus over max and finite
unions. Conversely compile one action and one successor per visible
reply into immutable phase-indexed tables. Induction establishes
the annotation as upper bound on every actual path, using no online
hidden estimator, meter, or retained action flag. The abstraction
adds no register, but where different future actions are needed,
their histories have to occupy different existing labels. For a
task with its own exact safety/forecast annotation, use both closure
conditions on the same tables and actual histories. This budgets
the same world trajectory, not a resampled reference. It does not
say posterior and cost can be separated for expected-loss objectives,
nor that a previous suffix alone handles arbitrary future sensing
kernels. The criterion is a bounded structural interface, not an
efficient solution to unrestricted controller synthesis.

Future shell: for each finite action/reply word z, the column q_z(i)
is the maximum additional cost of any path from i following z (bottom
if infeasible). Feasibility of that branch is max_i(v_i+q_z(i))≤B,
with bottom regarded as impossible, and separate feasibility bits
if one must know whether a safe branch exists. Thus fixed-budget
equality of these per-word budget tests is the coarsest quotient for
the **branch tests it declares**, and equality implies equal hard safety
for every common finite visible policy tree: test all its path prefixes.
Conversely a single word that distinguishes branch tests need not
distinguish whole policy-tree safety if a sibling response is already
unavoidably unsafe. We do not claim the branch quotient minimal for
arbitrary policy trees. Charge nonnegativity makes a terminal branch
check sufficient when that entire branch exists; checking all prefixes
also covers early stopping and individually requested tests.

## Fixed-cap operational minimality in a positive subfamily

Use static modes with positive prior, all replies positive in every
mode, and action charges depending on the mode but not the reply.
Allow an isolator for each mode i and c∈{0,...,B} charging c in i and
zero otherwise. Consider feasible entries 0 through B throughout,
with every mode reachable. If v_i < w_i choose c=B-v_i. Then this
one-action continuation is safe from v and unsafe from w, irrespective
of any other coordinates and every noisy outcome. Hence the vectors
are pairwise distinguishable by actual whole experiments at *fixed B*,
not merely by an artificial branch oracle; no strictly coarser
universal summary can certify all continuations. For a restricted
action menu, vectors can be behaviorally equivalent; no minimum
cardinality for individual task automata is asserted.

Smallest number of reachable modes for the correlation effect is two.
Let both modes be fair, unchanged by actions, with each early action
returning a fair coin independent of mode. Pick between two early
actions with respective costs (1,0) and (0,1), e.g. on externally
supplied initial case. Case is available at the early phase, not a free
later channel. Both early branches are safe at B=1. Conditioned on
either coin the mode posterior is still uniform and the spend law is
uniform at 0 and 1; global max is 1 and each separate marginal agrees.
Require next a probe charging (0,1). It returns an independent noisy
read of the mode (correct probability 3/4, both outputs possible).
The probe is safe after cost (1,0), not after (0,1);
global max plus worst increment incorrectly rejects the former.
A rule merging histories based on equal posterior and spend marginals
cannot correctly permit the former while forbidding the latter.
For a concrete common task on the two cases, supply a second probe
charging (1,0) with identical noisy output kernel. Predict the mode
with average error ≤1/4 **conditional on each early case**, with skip
permitted. With independent old coins, skip has error 1/2 in each
case. Two labels retaining the chosen early case and then taking the
opposite probe suffice (terminal labels store its binary reply).
One middle label selects the same probe in both cases, violates hard
budget on one, or skips and fails. Randomization cannot rescue this
joint hard-budget/error guarantee: any positive use of either probe
overflows in the mismatched case. This is not a claim of hard
correctness with a noisy observation. Error and hard budget have
different quantifiers here. Charge tests and scope do not require
making the latent unknown mode observable.

## Distinct support-zero extension

If reply e is unavailable from the high-spend mode, it must not
inherit that spend. Example at B=1, vector (1,0), a zero-cost reply e
available only from mode 1 (the second mode). Its exact post-reply
vector is (bottom,0), so a unit charge is subsequently allowed there;
retaining global maximum 1 would reject. The other reply can stop.
This example invokes genuinely unequal support and is not used in the
positive counterexample. Use the full joint edge table, not independent
maxima over cost and reply-support. Static modes, zero-cost restrictions,
and caps can be encoded as bottom/zero rows without exposing them to
the runtime controller.

### Explicit two histories and the accounting boundary

Take the visible histories (case A, action A, reply 0) and (case B,
action B, reply 0). Each has probability 1/2 given its case, whether
the latent mode is 0 or 1. Their conditional path-spend tables are

| visible history | spent in mode 0 | spent in mode 1 |
|---|---:|---:|
| (A, A, 0) | 1 | 0 |
| (B, B, 0) | 0 | 1 |

The analogous reply-1 histories give exactly the same ledger entries.
The hidden charge is modeled physical consumption, measured by the
experiment's audit definition, not an emitted receipt. The operator
gets no measured charge, budget alarm, overflow-driven action denial,
or hidden-state-dependent clock signal; a device providing any such
channel would require modeling and charging it. The worst-case ledger
guarantees that (unknown) actual total consumption stays within cap
on every admissible physical path. It is not a runtime estimate of
an actual externally metered spend. The noisy probe deliberately
informs only through its declared Bernoulli reply. The Lean spine
checks max/charge arithmetic, isolators, bottom and finite examples;
the controller, support and branch-quotient assembly is written.
