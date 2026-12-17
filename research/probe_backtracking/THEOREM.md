# Fixed-time search using only the original legal probes

Fixed baseline 468a5379bf9cf2fbaa841360d5e42398ec82e0d2. The inherited
mechanism model is [PROBES.md](../finite_precision_probes/PROBES.md).
This stage asks: with the same deployed cache and linear patch capacity,
can noisy calibration recover from wrong turns without a log log N cost?
The answer below is yes for the SPECIFIED tree dictionary and fixed noise.

## Model and quantifiers

N=2^m, m>=1; theta is an unknown leaf. Each physical query is one ORIGINAL
internal node v and returns q_v(theta)+tau Z, with q_v=-1 on its left
subtree, +1 on its right subtree, and 0 outside. tau>0 is known and fixed;
all physical Z are independent standard Gaussians. Policies are measurable,
may use independent seeds, and must obey a deterministic maximum number K
of physical calls. The guarantee holds for EVERY theta, not only a prior.
Here delta denotes calibration failure probability, not the inherited
curvature parameter; tau is calibration noise, separate from source-read noise.
Calibration ends before the unseen continuous task direction is revealed.
The original source and all pre-existing side information are independent
of theta; they cannot leak the mechanism outside the counted feedback.

The original per-source message and single deployment read remain exactly
unchanged. The shared global patch stores a leaf index in m bits, separately
counted from the state cache. Control state is transient: one current tree
node, a chain counter <=T, a batch accumulator and counters. It costs
O(m+log(T+1)) control bits plus the explicitly ideal real-valued calibration
accumulator. No additional state-dependent weight, deploy-time observation,
leaf probe or free persistent real coefficient is introduced.

## Legal one-batch controller

Attach an abstract infinite unary chain after EACH leaf. Chain edges are
control states, NOT new physical queries. Represent a state by an original
node and a nonnegative chain counter (positive only at a leaf).
Fix thresholds h=g=1/2 and q=max(1,ceil(32 tau^2)). A round always uses
exactly q physical calls to ONE legal node and averages them.

* At an internal node, query THAT node. If the mean is below -h, go left;
  above h, go right; otherwise go to its parent. At the root the middle
  outcome stays at the root.
* At a leaf or on its virtual chain, query the leaf's ORIGINAL physical
  parent. Multiply the mean by the sign selecting that candidate leaf.
  Above g, advance one chain edge. Otherwise retreat one edge; from the
  leaf itself this returns to its original parent.

Run EXACTLY T rounds, even after visiting a leaf. If at a leaf or chain,
output its leaf index. Otherwise output fixed index 0, and count that
unreached event as failure even if the default accidentally equals theta.
No failure flag needs extra persistent storage. Threshold ties have Gaussian
probability zero; the executable sends them to the middle/retreat branch.

The suggested q=max(1,ceil(8 tau^2 ln16)) also works by the same Gaussian
Chernoff calculation. The implementation's rational-friendly 32 is a
slightly larger sufficient constant, not an optimized batch size.

## The potential uses the INFINITE true chain

Extend the true leaf's m bits by infinitely many zero chain-edge labels.
For a state's finite path w, let c be its common-prefix length with that
infinite path, d=|w|, and Phi=2c-d. Phi starts at 0. A move toward the true
infinite path increases Phi by one; a move away decreases it by one. Root
rejection changes Phi by zero. In particular, from ANY wrong subtree the
parent is the correct direction, including arbitrarily deep wrong chains.
If Phi>=m, the first m bits are correct and the state is at the true leaf
or on its chain. Lean proves the actual list-prefix/edge statements and
both arbitrarily deep correct and incorrect chain cases.

Do NOT use the finite-state coordinate l truncated at m in 2l-d on the
true chain: there Phi=d, not 2m-d. The finite recursion in FIXTURE.md uses
that truncated l only to label states, with success l=m.

## Conditional probability, not an iid good-step assumption

A batch mean has variance v=tau^2/q<=1/32. Gaussian Chernoff gives
P(N(0,v)>=1/2)<=exp(-1/(8v))<=exp(-4)<=1/16, with the same lower tail.
The actual Gaussian tail lemma and the rational batch inequality are run
in Lean. Independence of the fresh raw samples gives the batch-mean law;
that operational specialization is a written step.

At a true internal node the mean is +/-1, so the correct child is selected
with probability >=15/16. At a wrong internal node it is 0, so the middle
outcome returns to its parent with probability >=7/8. At a true leaf or
chain the signed parent mean is +1. At its sibling's leaf or chain it is
-1; at any other wrong leaf or chain it is 0. Thus the correct direction
has conditional probability >=7/8 after EVERY possible history. There is
no assumption that the walk has stayed on the correct path.

Let G_j indicate a +1 good move, and put S_T=sum_j(2G_j-1). Root stays
only make Phi_T larger than S_T. The conditional exponential multiplier is

    E[2^(-(2G_j-1)) | history] = p_j/2+2(1-p_j) <=11/16.

Therefore E[2^(-S_T)] <= (11/16)^T, and

    P(failure) <= P(S_T<m) <= 2^m (11/16)^T.           (U1)

Lean checks this as an actual recursively normalized finite-history
expectation for arbitrary history-dependent conditional probabilities,
not an iid binomial calculation. The reduction from the Gaussian history
to those finite conditional probabilities and the original policy remains
written; it is not replaced by an unspecified proof axiom.

Take the smallest integer T with 2^m(11/16)^T<=delta, computed with exact
integer arithmetic for rational delta. Equivalently a sufficient horizon
is ceil((m ln2+ln(1/delta))/ln(16/11)). A simple fully explicit alternative
is T=4(m+k) when 2^-k<=delta: Lean proves the corresponding dyadic bound.
The physical cost is EXACTLY qT, hence

    K <= C max(1,tau^2) [m+ln(1/delta)].              (U2)

For fixed tau>0 this is O_tau(log N+log(1/delta)). It removes the former
log log N factor. It is not claimed optimal uniformly when tau varies.
[LOWER.md](LOWER.md) establishes the matching fixed-noise order under the
same deterministic-budget and uniform-confidence quantifiers.

## Failure and success examples

The executable forced-feedback regression (m=2, theta=0) reaches wrong
leaf 2 at round 2, retreats through the wrong subtree, and finishes at
the true leaf's chain after 8 rounds. All decision inequalities have
strict margins, so an open neighborhood of these finite Gaussian batch
means has positive probability. Stopping at the first leaf fails on that
same event. The fixed-horizon controller recovers. This is a trajectory
counterexample, not a numerical risk estimate.

The conservative asymptotic parameters are not necessarily cheaper at
small N: m=10,tau=1,delta=0.1 gives q=32,T=25,800 calls. The separate
54-call finite certificate in FIXTURE.md is the meaningful practical
same-budget separation. Its smaller q and unequal thresholds do NOT
satisfy the uniform-drift hypothesis above.

## Attribution and scope

Noisy decision-tree searching has a long prior literature; for example
Feige, Raghavan, Peleg and Upfal, *Computing with Noisy Information*,
SIAM J. Comput. 23(5), 1001-1018 (1994),
https://doi.org/10.1137/S0097539791195877, studies noisy decision/comparison
trees. The current contribution is a verified specialization and cost
accounting for this repository's particular internal-node Gaussian
calibration dictionary, not a claim to invent noisy search or a universal
LLM weight-update guarantee. We prove the needed model-specific steps
here instead of substituting a result from a different comparison model.
