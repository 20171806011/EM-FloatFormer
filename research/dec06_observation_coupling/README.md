# Memory for interpreting evidence, not predicting it

**Finding.** In this finite model, old information changes neither the joint
distribution of the future answers nor the joint distribution of the future
readings. An exact predictor of either distribution can throw away the whole
old record. But answering an arbitrary late question after a measurement
requires an n-bit deterministic cache to beat chance in the worst case.
One targeted read with that cache beats even the complete future sensor tape
paired with any smaller deterministic cache, on worst-state/query error.

This is a controlled counterexample for EM-FloatFormer Q7/Q9, not a new
claim about XOR, channel coding, or the novelty of this elementary example
in statistics. The interpretation is that a memory may have to preserve
**how an observation maps to a target**, not just what either will look like.
For background on comparing experiments for decisions, see [Blackwell
1953](https://doi.org/10.1214/aoms/1177729032). We do not invoke his theorem.

## Protocol and sharp worst-case result

* The old encoder observes exactly the polarity mask c in {0,1}^n and
  commits a deterministic b-bit message E(c). The query i in {1,...,n}
  is disclosed afterward. There is no other path from c to the reader.
* Z is a uniform independent n-bit vector, and the target is Z_i.
  The sensor reports Y_j = Z_j xor c_j xor N_j. The N_j are independent of
  (c,Z), mutually independent, with probability p of a flip, 0 <= p <= 1/2.
  A one-read protocol selects j after the query and before seeing Y.
  Our lower bound even grants the whole vector Y to any randomized reader.
* Worst-case risk is the maximum over c and i of the error averaged over
  Z, N and private decoder randomness. For each c and noise vector the map
  from Z to Y is a bijection. Therefore Y is uniform even conditional on
  (c,N); in particular neither the joint reading distribution nor the
  pre-read joint target posterior depends on c.

If b < n, choose distinct c,d with the same message and an index i on which
they differ. Couple the two worlds using the same uniformly sampled Y and
the same sampled N. The corresponding true bits are y_i xor c_i xor N_i
and y_i xor d_i xor N_i, hence opposite. For the same decoder random seed
its inputs are identical. Exactly one error occurs across each paired
outcome. Thus the two risks sum to 1 and the worst-case risk is at least
1/2; a fair guess attains it. The same argument grants the entire
*noiseless* masked vector; arbitrarily many rereads generated only from
that same vector with independent noise cannot fix the ambiguity.
This does not cover a new reference that sees the target or identifies c.

At b >= n, store c and read Y_i once, then undo c_i. Risk is p. Even granting
c and all Y, the remaining uncertainty about Z_i is exactly whether N_i
flipped, independent of Y, giving the matching lower bound p. Thus n bits
are necessary and sufficient for any worst-case tolerance in [p,1/2).
If i is known before encoding, one bit c_i suffices. The worst-case result
fixes a deterministic encoder and makes no claim for shared-randomness
encoders that average risk across changing partitions.

## Exact average-risk law

If c and i are also independent and uniform, let D_n(M) be the optimal
mean per-coordinate Hamming distortion of a codebook of at most M
binary n-vectors, using closest-codeword assignment. Then the optimal
error is exactly p + (1-2p) D_n(2^b), for either a single targeted read
or the entire tape. In each message cell, c_i has the same conditional
distribution after seeing Y as before seeing Y. With r mask states
having c_i=0 and s having c_i=1, predicting the decoded bit using the
majority polarity has error p + (1-2p) min(r,s)/(r+s). Sum over queried
coordinates and cells. These majority polarities form one reconstruction
word per cell. Conversely each codebook provides a protocol by storing a
nearest word index and undoing that word's polarity on reading Y_i.
Randomizing the decoder cannot beat the pointwise Bayes rule. This
does not depend on a claim about asymptotic code design.

## Checks and scope

```sh
# Lean 4.19.0
lean --trust=0 -DwarningAsError=true Coupling.lean > lean.log
python3 check.py > check.log
```

Six Lean theorems check the bijection, two-world exactly-one-error identity
over arbitrary tapes and readout functions, necessity of injectivity for
exact noiseless recovery, noisy one-read decoding, and the weighted cell
identity for integer noise weights. The finite probability coupling,
cardinality step, and codebook reduction are written proofs rather than
library-formalized probability or cardinality theorems. See the complete
axiom output in lean.log. The standard-library Python enumerator
independently scores arbitrary full-tape decoders cell by cell and compares
all 4,140 partitions at n=3 against exhaustive Hamming codebooks
(including p=0, 1/10, 1/4 and 1/2). At n=3, p=1/10 the exact average
risks for b=0,1,2,3 are 1/2, 3/10, 7/30 and 1/10.

## What this changes in an evaluation

Add a matched polarity control to a replay: balance the two reference
orientations without changing the histogram of either the target or the
new reading; randomize the orientation within a group, with an independent
record of it. Keep pre-read prediction and next-window prediction as
sham controls. After the same new reading, check whether only the
orientation-aware cache changes the answer in the expected direction.
If a direct decoder supplied with reference succeeds but a host with
the same reference does not, the failure is no longer explained by lost
calibration information alone. This experiment has not yet been run
on RF or language models. More capacity is not asked to fix a bad
comparator, and there is no energy claim.
