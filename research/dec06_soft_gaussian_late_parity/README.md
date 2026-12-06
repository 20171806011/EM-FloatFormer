# Soft observations create a cache regime that hard decisions miss

Take the [late parity problem](../dec06_noisy_late_parity/README.md), but
keep the analog measurements instead of replacing each by its sign.
A decoder allowed to make a nonlinear decision on just three admissible
true input pairs can reach a strictly lower error than it can on all
four. This opens an intermediate cache regime that simply does not
exist after hard decisions with the same sign-error probability.

For example, with a 10% error probability on each observed sign and a
15% per-query error budget, an unrestricted **hard**-bit decoder
requires one cache bit per pair. An unrestricted **soft** decoder uses
log₂(4/3) ≈ 0.415 cache bits per pair asymptotically. At the same noise
level, a deterministic affine soft decoder still needs one bit per pair.
The illustrative soft threshold is evaluated numerically from an exact
scalar equation given below.

## Model and cache thresholds

The state is n pairs of signs, the cache is written before the query
index is revealed, and the target is parity of the selected pair.
A two-read receiver observes U,V with independent unit Gaussian noise,
means (a x, a y), x,y in {−1,+1} and a>0. Thus a=μ/σ before normalization.
Require conditional error ≤δ for each state and each query, 0≤δ<1/2.
Only the selected pair can be observed and its coordinates are labeled.
The cache and decoder are deterministic. Write Q for the standard-normal
upper-tail function and

    p = Q(a), q = 2p(1−p), r_aff = Q(a/√2).

Let r3 be the exact unrestricted minimax error on a three-corner subset;
all such subsets are equivalent by sign flips and parity relabeling.

| Decoder / readings | Per-message corner capacity s |
| --- | --- |
| No read or one soft coordinate | 2 for all δ<1/2 |
| Both soft coordinates, affine threshold | 2 below r_aff, 3 at/above r_aff, never 4 |
| Both soft coordinates, unrestricted | 2 below r3, 3 for r3≤δ<q, 4 at/above q |

This gives minimum cache n bits for s=2, n log₂(4/3)+O(log n) for s=3,
and zero for s=4. For the lower bound, every cache cell lies in the
product of its n projections, each of size ≤s. For s=2 store parity.
For s=3 all three-corner patches are available by symmetry and the
[regular cover construction](../dec06_cache_read_compute/README.md)
applies; for s=4 no cache is required. Like the hard-bit note, this
does not charge template indexing or coefficient storage.

### Affine triangles and the four-corner obstruction

Without both coordinates, two true states with the same observed mean
and different parity cannot both have risk <1/2; a constant reaches
two. For an affine threshold based on both observations, giving
correct-label signed mean margin m>0 ensures error Q(m / noise SD).
The alternating signs on the four noiseless means are not linearly
separable, so some state has risk at least 1/2. A constant has risk 1
for at least one state.

For three means choose (++), (+−), (−+), with (++) the minority.
If the signed unnormalized margin is ≥g on all three,
subtracting the minority and each adjacent score forces
a u≥g and a v≥g where u,v are the score weights. Its noise standard
deviation is sqrt(u²+v²), so the margin-to-noise ratio is at most
a/√2. The rule U+V>a achieves this ratio at all three means.
These claims are specific to deterministic single affine thresholds.

### Exact unrestricted triangle equation

Let P0 denote the (++) Gaussian distribution and P1 the equally
weighted mixture for (+−), (−+). Treat the first as one hypothesis
and the second as the other. The likelihood ratio P1/P0 is
S(U,V)/2, where

    S(U,V) = exp(−2aU) + exp(−2aV).

Choose the minority output if S≤c. By symmetry, the error under
each majority corner is identical, namely r1(c)=P1[S≤c]. The
minority error r0(c)=P0[S>c] decreases continuously from 1 to 0
and r1 increases continuously from 0 to 1; Gaussian density is
positive and S has full support on (0,∞). Thus the equation
r0(c*)=r1(c*) has a unique solution. This equalizer is minimax:
it is a [likelihood-ratio rule](https://doi.org/10.1098/rsta.1933.0009)
and a Bayes decision for strictly positive hypothesis weights
chosen to realize c*. All three of its state risks are equal,
so its weighted Bayes optimum is also a lower bound on worst-case
risk for every decoder. The three-corner threshold is r3=r1(c*).

On the full square, an independent uniform prior on signs yields
independent posterior sign decisions, and their parity is the
Bayes decision; it has the same error q at every state, hence is
minimax. On the triangle this observed-sign parity rule still has
risk q at every state but is not Bayes for the weights realizing c*:
far enough in the negative-negative quadrant it chooses the minority,
whereas S>c* necessarily chooses the majority. This discrepancy has
positive probability and the likelihood inequality there is strict,
so r3<q for every finite a>0. Also r3≥p since the triangle includes
opposite-parity adjacent means; the minimax test for that pair uses
only the coordinate with different means and risks p. Finally
r3≤r_aff since the affine triangle rule is a feasible decoder.

| a | Unrestricted soft triangle r3 | Affine soft triangle | Unrestricted square q |
| ---: | ---: | ---: | ---: |
| 0.5 | 0.35114 | 0.36184 | 0.42668 |
| 1.0 | 0.20024 | 0.23975 | 0.26697 |
| 1.28155 (p=0.10) | 0.13129 | 0.18242 | 0.18000 |
| 2.0 | 0.03146 | 0.07865 | 0.04447 |

The square threshold is unchanged by hard decisions in this symmetric
case. The added value of soft measurements appears **after the cache
has ruled out some states**. The all-states no-cache accuracy does not
reveal that value. This is a model result, not measured RF evidence or
a conclusion about arbitrary Gaussian channels.

## Reproduce and check Lean scope

`bash verify.sh` (Lean 4.19.0, Python 3 and NumPy; optionally set LEAN).
Actual kernel checks with `--trust=0 -DwarningAsError=true` cover the
integer square obstruction, triangle component inequalities and
squared margin budget, and exact margin witness. The real geometry,
Gaussian probability, equalizer/minimax derivation and multicell
cover are written mathematics, not formalized here. The Python
calculation integrates the conditional Gaussian tail in one variable
and checks refinements at 384 and 768 quadrature nodes. It gives
numerical illustrations rather than certified interval arithmetic.
See [axiom output](lean-axioms.txt) and [exact saved run output](results.json).
