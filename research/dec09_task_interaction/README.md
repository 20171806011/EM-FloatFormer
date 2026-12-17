# A cache-sharing invariant can first appear in a three-way interaction

**Even complete pairwise task laws, isolated rate curves, and optimal
one-bit scores for every deployment mixture can all agree while the
two-bit sharing gain changes.** In a calibrated three-pilot example,
two different full-support worlds have the same entire one-bit
weighted-risk curve. Nevertheless their optimal two-bit average
risks are **1/6 and 1/24** at uniform task weights. At a third
limit world the rate drops to zero, changing the exact retained
memory requirement from three bits to two. This is a finite
source/coding statement, not an experiment fitting a neural host.

## Setup, observations and candidate invariant

There are m≥3 late tasks; T_i ∈ {-1,+1} is the sign of pilot i. Think
of m orthogonal calibrated baseband modes in the *same* record
(the checker constructs them using integer Walsh pilot signatures).
Each separately trained sign feature could be perfect from its own
projection; identical marginal validation of those features is not
enough to certify sharing. An encoder reads all signs, retains up to b
fixed bits, and **only then** receives the task index. The task head
reads the message and can output either sign. There are no additional
observations or session cues at readout. The score vector is
R_i=Pr(estimated T_i≠T_i), averaging over source records and any seeds
independent of them. A deployment mixture with nonnegative weights
w_i scores the linear risk sum_i w_i R_i; we keep weights symbolic and
they may sum to one. We separately discuss max_i R_i, not worst-state
risk. The b bits are peak retained payload; sensor buffers for
recovering physical coordinates are not modeled or charged here.

The source law is
P_theta(T=t)=2^(-m)(1+theta product_i t_i), -1≤theta≤1.
A physically realizable source can transmit m−1 independent fair signs,
choose an independent parity sign with mean theta, and choose the
last pilot sign to meet that parity. Every proper-subset marginal is
uniform: summing over one missing sign cancels the only interaction
term. Thus the complete single and pair reports agree across worlds;
each isolated task has risk 1/2 at zero bits and 0 at one bit. More
strongly, this is the entire family among binary joint laws with *all*
proper-subset marginals uniform. Expand the event indicator
2^(-m) product_i(1+t_i T_i) and take expectations: every nonempty
proper product has zero expectation and the sole free moment is
theta=E[product_i T_i]. We do not assert that parity alone determines
rate for general nonuniform or noisy feature sources.

Three tasks are the minimum under this proposed strong invariant:
with only two tasks, knowing the complete pairwise law already
specifies the entire target-vector law in the stated model. For three
tasks even all pairwise joint distributions leave theta undetermined,
with the same alphabet and same pre- and post-cache access in the
compared worlds.

## Exact half-alphabet Pareto boundary

Let b=m−1, K=2^(m−1), and p_*=2^(-m)(1−|theta|). Then:

- Deterministic nondominated vectors are exactly
  p_* (k_1,…,k_m), where all k_i are nonnegative integers
  and sum_i k_i=K.
- With independent randomization, the Pareto boundary is the simplex
  R_i≥0 and sum_i R_i=K p_*=(1−|theta|)/2; it is attainable with
  fixed decoders and no shared seed.
- For arbitrary fixed deployment weights the exact optimum is
  [(1−|theta|)/2] min_i w_i. For equal protection (minimum maximum
  task risk), it is (1−|theta|)/(2m) with a coin or
  p_* ceil(K/m) deterministically. If p_*=0 all collapses to zero.

**Converse.** A deterministic message defines one tuple of answers to
all hypothetical queries. At most K distinct source tuples occur as
such exact answers. Therefore for at least K of the 2^m possible source
tuples some task is wrong. For each task let n_i be its number of
erroneous source tuples (even zero-mass tuples can be counted). Then
sum_i n_i≥K and R_i≥p_* n_i. Choose integers k_i≤n_i summing to K;
the associated candidate boundary vector dominates this risk vector.
Also, any weighted loss is at least p_*K min_i w_i. Independent
randomizations cannot breach the linear risk-sum bound: fixing
encoder/decoder seeds gives a deterministic strategy. This argument
does not require separable or learned heads.

**Achievability.** Store any of the K majority-parity codewords. If
theta=0 choose either parity. A majority source tuple stores itself.
For each minority source tuple, flip *one* chosen sign to reach a
majority codeword and store that word. Each of the K minority tuples
has mass p_*, so arbitrarily assigning the K wrong signs across
tasks realizes every deterministic boundary point. Routing each
minority tuple's flip using a common set of probabilities proportional
to the desired task risks fills the continuous simplex. The seed
is local to the encoder and only the message is retained.
Zero risk for every task requires m bits when |theta|<1 and m−1
when |theta|=1, by the support count. Even within full-support worlds
the allowed-error rate can differ strictly well before the endpoint.

For contrast, fixed private fields give each task an independent
j-bit budget and its own decoder cannot read the other fields. At
m−1 total peak bits at least one task receives no information,
and the sharp weighted loss is (1/2) min_i w_i, even if a public
source-independent seed picks which field to omit. This exactly
matches the known optimal *weighted* loss for theta=0 but misses
the advantage for |theta|>0. Sharing can still spread worst-task
loss more evenly than a deterministic fixed split at theta=0.

## Identical optimal one-bit scores do not rescue the invariant

For m odd, consider any two candidate readout tuples. Let S be the
coordinates in which they differ and a_i the first candidate's sign
there. On equal coordinates the loss is w_i/2 by fairness.
On S choose the nearer candidate separately for each input.
Writing W=sum_i w_i, the resulting optimal risk for this pair is
(W−E_theta|sum_(i in S) w_i a_i T_i|)/2. If S is proper, the
expectation is independent of theta by the proper-marginal property.
If S is all coordinates, the absolute value is unchanged by flipping
every T_i, while the parity term changes sign for odd m. So the
expectation is again its value for uniform independent signs.
Adding an independent fair signed summand under that law cannot
decrease the expected absolute value (condition on the previous
sum and use convexity). An antipodal pair differing on every
coordinate is optimal. The argument is about optimal weighted
risk, not identity of the finite deterministic Pareto sets.

For m=3 the absolute expectation is max(max_i w_i,W/2): sort the
weights a≥b≥c and average the four values
a+b+c, a+b−c, a−b+c, |a−b−c|. The exact weighted rate curve is:

| Retained bits | Minimum weighted error |
|---|---:|
| 0 | W/2 |
| 1 | min((W−max_i w_i)/2,W/4), **any theta** |
| 2 | (1−|theta|) min_i w_i/2 |
| 3 | 0 |

For uniform deployment this is (1/2,1/4,1/6,0) at theta=0,
(1/2,1/4,1/24,0) at theta=3/4, and (1/2,1/4,0,0) at theta=1.
Thus even exhaustively evaluating all one-bit weighted objectives
could miss a gain at the next rate.

## Calibration and benchmark consequences

A prior audit may adaptively reveal feature labels, but if it never
sees **all m distinct features from any single record** (across all
visits), then it cannot distinguish these worlds, regardless of
how many independent records it sees. With random seeds fixed,
each terminal path on one record imposes equalities on the revealed
proper subset only; it is a cylinder of the same probability in all
worlds. Conditioning on already observed paths gives the same
per-reveal conditional laws, including scheduling between independent
records. Randomization preserves equality of transcript distributions.
Pooling pairwise reports from different records is therefore
not a substitute for a three-way matched physical calibration.

The sign of theta is immaterial for the *value* of the calibrated
optimum, but not for the codec. If the deployment parity can be
+theta or −theta and a fixed codec cannot determine which, its
worst-case weighted optimum is (1/2) min_i w_i, not the
environment-specific improved value. Indeed the mean of those two
source laws is P_0; at least one risk is at least the P_0 optimum.
Keeping every sign other than the lightest one and guessing the
omitted sign gives exactly that value in both worlds.
If calibration has no other transmitter metadata, it needs evidence
about the **signed** same-record interaction to implement the advantage
in both worlds. This calls for adequate sampling reliability and a
physically meaningful phase reference. The absolute moment alone
describes the rate but not its code.

In a real benchmark, hold the total peak budget fixed across
separately trained and jointly compressed features, draw same-record
task panels with stable feature lineage, and report the rate vector
at multiple budgets rather than one weighted mean. This construction
extends the isolated-versus-joint distinction beyond a single
synthetic objective or choice of weights. It does not show arbitrary
realistic tasks obey this one-parameter family, nor provide a general
method of learning all relevant interactions.

## Replay

```bash
python3 -B verify.py | cmp - exact-check.txt
lean --version   # verified with Lean 4.19.0, release
lean --trust=0 -DwarningAsError=true TaskInteraction.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

The exact independent Python oracle synthesizes integer Walsh-chip
waveforms, recovers features by matched projections, enumerates all
4,140 deterministic partitions of eight source states, checks the
full three-task deterministic two-bit frontier for seven parity
biases and all budgets for eleven mixture choices, and separately
audits 812 proper-subset tables, 189 adaptive transcript comparisons
and 1,351 constructive neighbor witnesses. No measured waveforms,
model calls, numerical fitting or paid compute are used.

Eleven Lean declarations pass strict kernel checking, including
the general exact-decoder image size and least-error mass lemmas,
balanced pair cylinders, the one-coordinate toggle construction
and parity symmetry on triples, and the three-weight absolute
sum identity. The full probabilistic family, adaptive transcript
argument, convexification and normalized all-m formula are written
proofs rather than end-to-end Lean statements.
