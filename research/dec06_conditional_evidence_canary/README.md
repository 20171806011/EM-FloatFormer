# A pair can certify one evidence merge, but pairs can miss a whole compressor failure

A benchmark can find **almost no loss on every pair of possible states**
and still lose **50 percentage points** when several states remain plausible
after reading the cache. This does not contradict the following local
result: if only one compressed observation bin is being audited,
a two-state prior is always enough to attain its worst loss.
The distinction is between an individual merged bin and an entire
compressed observation transcript.

This is a finite Bayes-error calculation in the spirit of
[Blackwell's comparison of experiments](https://doi.org/10.1214/aoms/1177729032),
not a replacement for that theory. It targets deterministic compression
and binary late questions with zero-one cost. There is no claim of
novelty for Bayes-risk monotonicity, and no RF experiment.

## Setup

Let K_i(y) be the observation probabilities given state i. The stored
cache restricts or reweights the states, summarized here by an arbitrary
prior pi. A fixed binary question labels each state positive or negative.
The reader is Bayes-optimal and knows pi. Compare reading y with reading
only a deterministic bin T(y). For a particular bin F, define
P(y) = sum of pi_i K_i(y) over positive states, and Q(y) likewise
over negative states. These are joint masses, not normalized distributions.
The bin's **absolute contribution** to the increase in Bayes error is

    Delta(F) = min(P(F),Q(F)) - sum_{y in F} min(P(y),Q(y)).

It is nonnegative and all bins' contributions add. We optimize over
priors, not over the choice of T; a real cache may permit a narrower
family of priors than this worst-case audit.

## Exact worst contribution of one bin

For each pair i,j with opposite labels and positive masses
m_i=K_i(F), m_j=K_j(F), let P_i=K_i(. | F), P_j=K_j(. | F). Define

    L_ij(F) = [m_i m_j / (m_i+m_j)] TV(P_i,P_j).

Use zero for pairs with either mass zero. The supremum of Delta(F)
over **all** priors is precisely the largest L_ij(F), or zero if there
is no eligible opposite-label pair. Here TV is half the L1 distance.
The maximizing pair witness puts prior mass m_j/(m_i+m_j) on i and
the remaining mass on j, so the two labels have equal total joint
mass inside F. If the only two letters are y and z, the formula is
the absolute cross-product difference
abs(K_i(y)K_j(z)−K_i(z)K_j(y)) / (m_i+m_j).

**Upper bound.** Let A=P(F), B=Q(F), c=min(A,B). If c=0 the
bin loss vanishes. Otherwise let Pbar=P/A and Qbar=Q/B within F.
For A≤B, the loss is sum_y max(A Pbar(y)−B Qbar(y),0),
which is at most c TV(Pbar,Qbar); the other ordering is symmetric.
Write Pbar=sum_i alpha_i P_i and Qbar=sum_j beta_j P_j with the
mixing weights conditioned on F and on the respective label.
By the triangle inequality,

    TV(Pbar,Qbar) ≤ sum_ij alpha_i beta_j TV(P_i,P_j).

If L is the largest pair score, the right side is bounded by
L (sum_i alpha_i/m_i + sum_j beta_j/m_j). The quantity in
parentheses multiplied by c is at most 1: replace c by A on the
first half and B on the second half, and you recover the total
prior mass of the states that can emit F. This proves Delta(F)≤L.
The pair witness balances the bin masses and gives equality.

For all bins together, max_F L(F) lower-bounds worst loss and
sum_F L(F) upper-bounds it; the largest per-bin losses need not
occur at a common prior. These bounds also show that a bin loses
nothing for all priors for this task iff its opposite-label
conditional laws coincide whenever both labels can occur there.
Requiring all binary labels recovers the familiar requirement
that nonzero likelihood columns inside a merged bin be proportional.

## A many-bin failure that no pair test sees at full strength

For each k≥2, use 2k raw letters (i,0),(i,1) with compressed
output i. There are k negative states N_i and one positive state P.
N_i produces (i,0) deterministically, and P emits a uniformly
chosen (i,1). The true label can be read exactly before compression.

Any two-state prior with opposite labels uses (N_i,P) for some i.
It can produce ambiguity only in bin i. With N_i prior t and P
prior 1−t, its compressed error is min(t,(1−t)/k),
which is at most 1/(k+1), with equality at t=1/(k+1).
A same-label pair has zero error. Yet with prior 1/2 on P and
1/(2k) on each N_i, the two labels emit exactly the same
compressed distribution. Compressed error is 1/2. Thus
**even optimizing every pair's prior** can understate the whole
compressor's worst loss by a factor (k+1)/2. With k=32 the
largest pair loss is 1/33, versus 1/2 on the mixture.
This is an exact model failure, not measured performance on a dataset.

For evaluation, use the local pair witnesses to identify which merges
can lose information, then add mixed-state stress tests across bins.
A low maximum pair loss for an entire compressor is not a certificate.

## Verify

`bash verify.sh` with Lean 4.19.0 and Python 3
(`LEAN=/path/to/lean` as needed). Kernel checks with
`--trust=0 -DwarningAsError=true` cover local integer Bayes-risk
identities, the algebraic pair ceiling and its equality, and the balanced
bin tie. General finite probability normalization, TV mixing and
worst-prior reduction are written above, not an end-to-end Lean proof.
The rational script tests 10,500 prior/bin cases, 420 exact pair
witnesses and five growing counterexamples. See [axioms](lean-axioms.txt)
and [saved output](results.json).
