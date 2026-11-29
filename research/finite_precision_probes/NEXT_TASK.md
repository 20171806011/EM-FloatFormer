# Next falsifiable problem: can probe feedback choose a transferable patch?

Preserve the now-established finite dyadic representation and its distinct
engineering interface. Do not spend another stage tuning its last digits.
The next issue is identifying a useful update, not whether its operation
can be represented once the mechanism is known.

Test a precisely restricted dictionary: N=2^m possible mechanisms
f_theta(x)=x_theta on a compact continuous cube. The same linear reader
class can express every correct patch e_theta, with an m-bit global index
and a fixed public expansion rule. Every allowed calibration probe is an
internal binary-tree node: -1 on its left subtree, +1 on its right,
zero outside. Compare k probes selected in advance with probes chosen
from earlier feedback. Count global mechanism storage separately from the
unchanged per-sample A2 cache; use the same deployed reader capacity.

Candidate, NOT YET A RESULT OF THIS FIRST MILESTONE: k preselected nodes
have at most 2k+1 noiseless transcripts, giving uniform-prior squared patch
risk at least 1-(2k+1)/N. A noiseless oracle can simulate the corresponding
Gaussian experiment, so noise cannot improve that bound. Adaptive descent
uses m noiseless probes, or O(m log(m/delta)) repeated Gaussian probes to
obtain an error probability <=delta. Verify full-source/query risk, the
same dictionary, independent noise, all storage, and the first-error
quantifiers. Do not use a point representative in place of a continuous
positive-mass query/source result.

A clean proof of the transcript bound may use the deepest queried node
containing the unknown leaf: its index and left/right sign determine the
entire transcript, with one extra all-zero case. Confirm that all other
queried nodes are ancestors with determined signs or give zero; this is
where the dictionary's nested/disjoint geometry matters. Arbitrary coded
probes are OUTSIDE this converse. Shared weights are an operation, while
the stored leaf index is genuine mechanism information.

The stringent claim 'strictly improves every direction with x_theta!=0
and does not harm any direction with x_theta=0' must be separated from
average improvement. It appears to force a patch c e_theta, 0<c<2; a
posterior-average patch can help average risk without identifying theta.
This distinction is a useful prediction to test, not wording to gloss over.

Success: a written quantitative separation with a continuous task law,
actual Lean core checks and a reproducible finite dictionary experiment,
or a counterexample to its stated bound. Stop if the claimed advantage
uses an uncounted new probe, a different dictionary, additional reader
power or hidden mechanism weights. Preserve failure evidence instead of
turning a restricted dictionary result into a universal learning claim.

Optional subsequent conjectures, not requirements for this stage:
(1) Gaussian tree search with a parent-check and backtracking may remove
the extra log m factor. (2) Scaling and squaring the smooth reader's
exponential may give O(log(1/epsilon)) arithmetic gates at the optimal
polynomial degree. Both need independent full-risk/quantization proofs;
Chebyshev expansion size is not itself an arithmetic circuit lower bound.
