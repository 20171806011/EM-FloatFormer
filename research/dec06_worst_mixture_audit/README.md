# How many plausible states does a compression stress test need?

A pairwise stress test can miss most of the harm from compressing observations.
This note gives an exact finite audit that returns a worst mixture, not merely
a warning that such a mixture exists. It extends the
[one-bin and many-bin canary](../dec06_conditional_evidence_canary/README.md).

For a fixed binary question, a finite channel and deterministic observation
compression, let **r** be the rank of the compressed balance rows that can
contribute nonzero loss. Some worst prior uses at most **r + 1** states
(or the total number of states, if smaller). This is a sharp bound. In the
32-bin example, a pair exposes at most **3.03 percentage points**, any mixture
of five states at most **11.11 points**, and only a mixture of all 33 states
can expose the full **50 points**.

## Definition

There are n states with prior p, labels s_i in {-1,+1}, a normalized observation
kernel K_i(y), and a deterministic map T(y) from raw symbols to output bins.
The decoder is Bayes-optimal and knows p. Set

    d_y(p) = sum_i p_i s_i K_i(y)
    d_F(p) = sum_{y in F} d_y(p)
    G(p)   = (sum_y |d_y(p)| - sum_F |d_F(p)|)/2.

The identity follows by expressing the 0–1 Bayes error at each output as the
minimum of its positive and negative joint masses. G is the increase in
Bayes error under compression. For each bin F take row vector
a_F with entries s_i sum_{y in F} K_i(y). Single-symbol bins and bins
reached by at most one label have identically zero gap and may be removed
from both sums. Let r be the rank of the remaining rows. Bins with identically
zero gap not recognized by these tests need not be removed.

## Exact audit and proof

1. Split the prior simplex into closed sign regions using the remaining
   compressed ties a_F p = 0. On each region the pooled absolute-value sum
   is affine. The raw absolute-value sum is convex. Thus G is convex on
   each region even though it need not be convex across regions.
2. Each nonempty region is a compact polytope. Any point is a convex
   combination of vertices. By the convexity inequality at least one
   region vertex scores at least as high as that point. In particular
   some vertex attains the global maximum.
3. A vertex with support S of size s has s-1 free simplex directions
   after imposing normalization. If the active tie rows, restricted to S,
   together with normalization do not have rank s, pick a nonzero direction
   on S annihilated by all of them. Perturb sufficiently little in both
   directions. Positive weights stay positive, active ties stay tied, and
   the finitely many strict signs stay strict. That contradicts extremality.
   So there are s-1 tie rows independent together with normalization and
   s <= min(n,r+1).
4. For each support within the bound and each choice of s-1 tie rows, solve
   the exact equalities with normalization. Keep positive solutions and
   evaluate the original G. There is no need to enumerate raw signs or even
   the feasible compressed sign regions: a retained prior belongs to some
   region, and every optimal vertex is included. With a support cap, apply
   the proof on the union of simplex faces inside the cap and enumerate only
   those supports. This is combinatorial, not a polynomial-time guarantee.

The proof uses the standard convexity inequality and finite polytope facts;
see [Boyd and Vandenberghe, Convex Optimization](https://web.stanford.edu/~boyd/cvxbook/).
The result is a finite stress-test recipe, not a general new comparison
theorem for statistical experiments.

## Sharp support curve

Use k bins, with one deterministic negative state in each bin's left raw
symbol and one positive state uniform across all right raw symbols. Raw
error is zero for any prior. If the positive weight is p and a prior has
support at most s, at most m = min(k,s-1) negative states can overlap it.
The pooled error is bounded by both 1-p and mp/k. If the positive state
is missing the error is zero. The maximum of the smaller bound is attained
at p = k/(k+m) with weight 1/(k+m) on each of m selected negative states,
and is exactly m/(k+m). The k balance rows are independent since their
projections onto the negative coordinates form a negative identity matrix.

At k=32 the exact best losses for support caps 2, 3, 5, 9, 17 and 33 are
1/33, 1/17, 1/9, 1/5, 1/3 and 1/2, respectively.
A few added examples per trial need not fix the failure of pair testing.

## Reproduce and interpret

    LEAN=/path/to/lean ./verify.sh

The Python 3 standard-library reference implementation uses exact rational
arithmetic; see audit.py and results.json. It checks random channel optima
against sampled simplex grids, exhaustively enumerates small canary support
caps, and evaluates the explicit large canary witnesses. The grid checks
are regression tests, not a proof of optimality. For the 32-bin example the
matching upper bounds follow from the formula, not exponential enumeration.
The six Lean 4.19.0 declarations check homogeneous common-sign subadditivity
and the cleared-denominator canary bound and equality. The polytope, rank
and real-prior arguments are written proofs, not Lean-checked statements.
The verifier runs with trust level zero and treats warnings as errors;
lean-axioms.txt lists exact dependencies.

A witness is a prior over states that remain plausible after reading a cache.
The unrestricted audit is a synthetic stress test. It does not imply the
witness can arise under a particular RF protocol. For a finite list of attainable
posteriors, score the list. For a polytope of attainable posteriors, intersect it
with the sign regions and include its active constraints. The unrestricted
sparsity bound need not survive: the admissible set may even be a singleton
with full support. Before claiming compression harm in recordings, define
attainable posteriors using the actual cache and acquisition protocol. This
note does not measure RF performance, physical reads or energy.
