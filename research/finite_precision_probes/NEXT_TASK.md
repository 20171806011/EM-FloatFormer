# Next falsifiable task: noisy probe backtracking

Continue from this branch's final verified commit. Do not repeat the
dyadic coefficient theorem, bounded-word interface, or the already proved
preselected/adaptive restricted-dictionary separation. Full formalization
boundaries remain in FORMAL_COVERAGE.md.

## What changed, what was excluded, what deserves reconsideration

A short cache can be computationally usable with modest per-coefficient
precision, while the correct shared weight patch still has to be identified
from feedback. In the specified tree dictionary, 100 adaptive noisy probes
already have a strict risk upper below the universal 100-preselected lower
at N=1024. More computation on an indistinguishable transcript does not
replace a new likelihood. Average task gains are not certainty-level safe
improvement of every direction.

## Bold conjecture, still unproved

A reusable patch may be found by a navigator that can notice a wrong turn
and return, instead of requiring almost every individual turn to be right.
Under the SAME internal-node dictionary and fixed Gaussian noise tau>0,
perhaps O(log N+log(1/delta)) probes suffice to identify the correct leaf
with error <=delta. The current proven policy uses
O(log N log(log N/delta)); the extra log log N is not a lower bound.

## Smallest meaningful test

At a node, its response has mean +/-1 if theta is inside the subtree,
and mean zero if it is outside. Use a CONSTANT-size local test to decide
whether to move down or back to the parent; at a candidate leaf use a
parent/sign check or an explicitly permitted validation construction.
Every actual call, including validation and backtracking, must use a legal
internal node and be counted. A leaf oracle is NOT in the dictionary.
The controller must have a rule at the root and at leaves, a fixed or
properly bounded stopping budget, and an explicit final leaf index.

First falsifiable milestone: give a uniform drift/potential lemma that
also covers WRONG subtrees, together with a stopping-time tail bound.
A proof only conditional on staying on the right path repeats the old
policy and cannot remove its union-bound logarithm. Then implement the
exact policy with call counters, independently run finite Gaussian
regressions, and prove the full all-leaf confidence bound. Keep the m-bit
persistent mechanism index, unchanged per-sample cache/read count and
same patch class. Temporary search state and arithmetic are a separate
reported cost.

Stop or revise the conjecture if the claimed drift requires an illegal
query, if leaf validation costs an uncounted logarithmic factor, or if
only favorable-noise paths were analyzed. A precise counterexample to a
candidate controller is useful. Do not call a finite Monte Carlo slope
an all-scale theorem, or a failure of one controller a general lower bound.

## Optional independent circuit candidate — unverified here

There is a separate proposal to realize the existing smooth sawtooth
reader using O(log(1/epsilon)) arithmetic gates by Taylor approximation of
a scaled fundamental complex exponential followed by repeated squaring
and O(log(1/epsilon)) harmonic recurrences. Its degree could still be
optimal even though its expanded Chebyshev representation is large.
Degree <=2^(multiplication depth) would give a corresponding lower bound
inside the specified arithmetic-circuit model. Coefficient/affine rounding,
power-error amplification, full Gaussian tails and the exact gate model
ALL need independent verification. No circuit code, Lean proof or verified
gate/word-width theorem for that proposal is delivered in this stage.
