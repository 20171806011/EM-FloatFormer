# Matching order for fixed noise, fixed budget, uniform confidence

Use exactly the model in THEOREM.md, m>=1, known fixed tau>0. Let K be a
deterministic maximum physical-call budget; independent randomization is
allowed. All confidence statements below are required for EVERY leaf.
Variable-length expected budgets are not substituted for K. A policy
using fewer calls can be padded with legal root probes whose answers are
ignored. These lower bounds allow more workspace and arbitrary real
patches, so also apply to the actual m-bit persistent index budget.

## 1. Ternary transcript counting

Give the policy noiseless responses from {-1,0,+1}, then add its own
independent pre-sampled Gaussian tape to simulate its noisy observations.
Fix this tape and every policy/output seed. Even though the queries are
adaptive, their next actions and all observed real values are now functions
of the preceding ternary responses. There are at most 3^K transcripts.
One transcript can decode correctly for at most one theta. For uniform
theta, success is <=3^K/N for every fixed tape, and thus after averaging.
Uniform confidence 1-delta implies

    (1-delta) N <=3^K.                                (L1)

Lean checks the injectivity on the correct-decision subset and its exact
cardinality consequence. The operational simulation/conditioning remains
written. This avoids needing an unproved information bound for a continuum
of raw Gaussian readouts; one can alternatively use conditional information
<=log_2 3 per call. For any fixed delta<1, (L1) gives Omega(log N).

## 2. Two-mechanism high-confidence bound

Choose two distinct leaves (siblings suffice). For any legal probe the
two Gaussian means are in [-1,1], hence differ by at most 2. Its full
real-line Hellinger affinity is

    integral sqrt(phi_(a,tau^2)(y) phi_(b,tau^2)(y)) dy
       =exp(-(a-b)^2/(8tau^2)) >= exp(-1/(2tau^2)).     (L2)

Lean proves the pointwise Gaussian-density identity, actual normalized
integral and bounded-mean consequence. This is not a clipped likelihood.

For an adaptive policy, at the same seed and observed history its next
chosen node is the SAME function in the two worlds. Write the joint
history densities relative to the seed measure times Lebesgue measure.
Integrating the last observation first and using (L2) multiplies their
affinity by at least exp(-1/(2tau^2)). Tonelli applies to nonnegative
integrands. Iterating over the K calls gives

    A(P_0,P_1) >= exp(-K/(2tau^2)).                    (L3)

This works with adaptive queries and independent randomized seeds. It
does not treat the transcript coordinates as independent. Lean checks
the abstract recursion's power consequence; the density-kernel/Tonelli
assembly for this sequential experiment is still written.

Let E be the event that the final answer is leaf 0. Confidence in both
worlds implies p=P_0(E)>=1-delta and q=P_1(E)<=delta. Cauchy-Schwarz on
E and its complement gives

    A(P_0,P_1) <=sqrt(pq)+sqrt((1-p)(1-q))<=2sqrt(delta).

Thus exp(-K/tau^2)<=4delta, or

    K >= tau^2 ln(1/(4delta)).                        (L4)

The binary square-root and logarithmic implications are in Lean. The
actual two-event Cauchy-Schwarz specialization remains written. This is
an affinity proof of the requested high-confidence term, rather than a
claim that a Gaussian KL estimate alone supplies a testing lower bound.
For comparison, the one-call KL is (a-b)^2/(2tau^2)<=2/tau^2, and the
adaptive KL chain rule gives <=2K/tau^2. To explicitly cross-check the
confidence order, data processing to E gives binary KL at least
(1-2delta) ln((1-delta)/delta), for delta<1/2. Its monotonicity follows
by differentiating in p>=1-delta and q<=delta; hence
K>=(tau^2/2)(1-2delta)ln((1-delta)/delta), again Omega_tau(ln(1/delta)).
The Gaussian log-density ratio has conditional mean (a-b)^2/(2tau^2),
which justifies the chain-rule summands under the same adaptive action
function. This KL cross-check is written only and is not needed for (L4).
For siblings only their real common parent distinguishes their means.

Combining (L1), (L4), and m>=1, with delta<=1/4, gives

    K_star(m,delta;tau) = Theta_tau(m+ln(1/delta)).     (L5)

The upper is the one-batch controller in THEOREM.md. Additive constants
such as ln4 are absorbed using m>=1. This is fixed-positive-noise order,
not a uniform sharp joint law in tau. At tau=0, m noiseless tree queries
already have zero error; at m=0 there is nothing to identify.

## 3. Continuous unseen tasks and arbitrary linear patches

For independent X uniform on [-sqrt(3),sqrt(3)]^N, retain the baseline
identity E_X[(w dot X-X_theta)^2]=||w-e_theta||^2. The task law is full
continuous positive-volume, not a selected set of coordinate directions.
Calibration is completed before X is revealed. The dimension grows with
N, and the mechanism patch is shared across the whole task family.

The one-hot output gives risk <=2delta for every theta. Attached to the
original state reader, independent mean-zero X removes the cross term,
so risk is the unchanged source-reader risk R0 plus this mechanism risk.
No source cache or extra deployment sensor read is spent.

Conversely, take ANY output linear patch w, even with relaxed real-valued
storage. Decode the largest coordinate, with a fixed tie rule; this is
nearest-one-hot decoding. If it chooses j!=theta, then w_j>=w_theta and

    ||w-e_theta||^2 >= (w_theta-1)^2+w_j^2 >=1/2.

The last inequality is checked in Lean. A per-mechanism expected patch
risk <=eta therefore yields identification error <=2eta. For 0<eta<=1/8,
(L1) and (L4) apply with delta=2eta. Choosing the one-hot controller with
delta=eta/2 gives the converse direction. Consequently the fixed-tau
optimal deterministic call budget for WORST-MECHANISM continuous-task
expected linear-patch risk eta is Theta_tau(m+ln(1/eta)). This is not merely
a lower bound for a particular estimator. It remains specific to the
specified probe dictionary and patch/task model.

The inherited preselected bound still gives risk >=1-(2K+1)/N under a
uniform prior. Adaptation therefore changes constant-risk calibration
cost from Omega(N) to Theta(log N) in this model. None of this promises
strict improvement of EVERY task direction with certainty: the finite-
Gaussian mutual-absolute-continuity obstruction from the baseline remains.
