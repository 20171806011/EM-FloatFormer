# Finite-label rigidity supplement | 13 Dec 2026

Independent question after the all-q passive theorem; the earlier package
is unchanged. Same deterministic P4/P4+ and next-A absolute probability
metric. No fresh observation or feedback. Labels may be renamed at every
time. The forecaster can be fully clocked, including decoding. Require
accuracy at every history for the main result; test whether an eventually
accurate or merely eventually stationary rule makes a difference to the
finite proof. Never assume initial time is already in a rigid regime.

Primary claim to try to refute: q=4, any accuracy e<1/24 (x radius r=4e)
forces the late transitions, up to per-time relabeling, to be
A→0, B→3, L(j)=floor(j/2), H(j)=2+floor(j/2). Do not assume interval
labels or a divisibility condition on N. At a mesh with N=2^n, integer
k>2rN and 3k<N, use left parent marks 0,k,2k,3k and right parent marks
N-3k,N-2k,N-k,N. Distinct marks must force the same ordering of labels
from either side even when endpoints do not line up. L and H reach
the midpoint from distinct histories, and are NOT assumed to agree.

If this succeeds, try the following generalization: m=q−1 odd ≥3,
mk<N. The child landmarks are the even parent marks under L, and the
reflected even parent marks under H. Show the endpoint orientation
is forced by a spare-label contradiction. Force successive odd parent
updates by backward elimination. Anchor repeated applications in actual
resets at late times, not assumed access to a posterior.

Predicted sharp Pareto costs when 1/(8q) ≤ e < 1/(8m), q even ≥4:
* The smallest worst discrepancy at the midpoint posterior alone,
  including the endpoint-reset pair, is 1/(2q)−2e.
* If q is a power of two, the smallest worst discrepancy across every
  tied posterior at equal times is instead (1/4−2e)/(q−1), since all
  adjacent cell boundaries have dyadic witnesses. If the odd part of
  q is >1 the affected edges are disjoint and the first value suffices.
* At the tied threshold the discrepancy can drop to zero. At q=4 test
  both objectives separately, the empty history, all four symbols,
  nonaligned parent grids, resets and a q=2 negative control. Check
  whether global ties alter the attainable tradeoff.
* Test the finite q=4 obstruction by independent exact finite search and
  Init-only Lean 4.36.0 if feasible. Make explicit which claims are
  written and which have kernel proofs. No repeat of older 4096-table
  search, no external services, no publication, no edits to old artifacts.
