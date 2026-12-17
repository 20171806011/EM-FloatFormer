# Noisy late parity: when one operation saves a full bit per pair

For the same late-query cache problem as the [noiseless model](../dec06_cache_read_compute/README.md),
independent sensor errors create two distinct thresholds:
q = 2p(1−p) and a = 2p−p². At a per-query error budget `q ≤ δ < a`
(and δ < 1/2), an unrestricted decoder needs **zero** cache, while a
deterministic affine-threshold decoder still needs **one full bit per
pair**. This interval has width p² before clipping to 1/2. At p=0.10,
the contrast occurs between an 18% and a 19% allowed error probability.
This is a comparison of finite hard-bit receiver models, not of
continuous RF phase or Gaussian soft information.

## Model and deterministic cache rates

There are n arbitrarily chosen ordered bit pairs. Store a fixed-length
message before seeing which pair i is queried. The target is that pair's
parity. One or both hard bit observations are available for the queried
pair; the channel independently flips each observed bit with probability
p, 0≤p≤1/2. Demand error probability ≤δ for **every state and every
query**, over observation noise. Unlike the noiseless lossy variant,
there is no averaging over query indices. Coefficients/choice of
decoder may depend on the cache and query, not on hidden state. An
affine threshold acts on the two observed labeled bits and returns one
bit. There are no data-dependent action labels or extra observations.
The encoder is deterministic and knows the true pairs.

For 0≤δ<1/2, let s be the maximum number of *true* corners on which a
single local decoder meets the required sensor-error budget:

| Reader and deterministic decoder | Local capacity s |
| --- | --- |
| No read or one read | 2 |
| Two reads, unrestricted (one multiplication suffices) | 2 for δ<q, 4 for δ≥q |
| Two reads, affine threshold | 2 for δ<a, 3 for δ≥a |

The final affine branch exists under δ<1/2 only when
p<1−1/√2. For s=2 the minimum is exactly n bits; for s=4 it is exactly
zero. For s=3 it is n log₂(4/3)+O(log n), so the normalized rate is
log₂(4/3). This is not an exact finite block size for s=3.

### Why the capacities differ

The independent flip weights are
A=(1−p)^2, B=p(1−p) for each single-flip outcome, and C=p². Thus
A≥B≥C≥0, A+2B+C=1, and A+C≥2B.

* A constant parity answer is correct on two true corners regardless of
  the channel. A coordinate-based rule has third-best true-corner
  risk at least 1−p≥1/2 (constant rules have third risk 1).
* The observed parity achieves error 2B on every true corner. Its
  complement has risk 1−2B≥1/2. The 14 remaining two-bit truth
  tables are affine thresholds: constants, the four single-coordinate
  rules, the four singleton outputs and their four complements.
* A singleton decoder that predicts 1 only at observation 01 has
  true-corner risks B, 2B+C, 1−C, B on 00,01,10,11. This reaches
  three at threshold a. In general, a singleton at a true parity-1
  corner (or its symmetric complement case) has those four risks
  up to permutation. Other singleton cases have risks C, A,
  1−B, 1−B. Therefore no affine threshold attains three below a or
  four below 1/2. In particular no deterministic map attains
  three below q, including parity and its complement.

### Lift to all late queries

For any cache message, project its admissible true states onto each
queried pair. Each projection has at most s elements, so at most s^n
states fit that message. There are 4^n states. For s=2 store the true
parity bits; s=4 read and compute observed parity. For s=3, relabeling
input bits and complementing the parity answer as required moves the
single inadmissible corner to any of the four locations while
preserving independent flip noise. The products of these three-corner
sets form a regular cover, with coverage fraction (3/4)^n per template.
The greedy bound from the previous note gives at most
ceil((n ln 4+1)(4/3)^n) messages. The encoder chooses a covering
template; efficient selection and decoder coefficient storage are not
addressed.

## One extra resource changes the boundary again

If the decoder may use fresh private randomness and the error budget
averages over that randomness as well as sensor noise, a **zero-cache**
randomized affine decoder attains the sharp worst-corner error
1/4+q/2. This is strictly less than 1/2 for p<1/2. Select uniformly
among the four classifiers obtained by reversing observed parity at
one observation corner. Each is affine; for every observed corner
this flips the parity answer with probability 1/4. The resulting
error is (3/4)q+(1/4)(1−q).

For the matching lower bound, under a uniform true corner, observed
corners are uniform, and true parity differs from observed parity
with posterior probability q at each observed corner. Every affine
classifier disagrees with observed parity on at least one of four
observed corners. Its average risk is at least q+(1−2q)/4. A mixture
cannot have smaller average risk, and worst-corner risk is at least
the average. This is a zero-cache characterization only, not the
full randomized cache curve. Averaging numerical scores before
classification, or guaranteeing error for every seed, is a different
model.

## Verify

Run `bash verify.sh` (Python 3, Lean 4.19.0; `LEAN=/path/to/lean`
if needed). Exact integer enumeration verifies 101 flip probabilities,
all local decoder risk tables and the four-rule mixture. The Lean
kernel verifies symbolic integer-weight local bounds and witnesses,
including the averaged risk identity and affine floor, with
`--trust=0 -DwarningAsError=true`; [axioms](lean-axioms.txt).
Rational probabilities follow by normalization; general real
probabilities, cache-cell covering and randomized averaging are given
by the written argument, not an end-to-end Lean development. No live
capture or measured energy is involved.
