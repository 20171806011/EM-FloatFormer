# Formal coverage: representation and machine

The written representation theorem is in REPRESENTATION.md; the separate
engineering contract is in MACHINE.md. Neither is currently packaged as
one end-to-end Lean theorem. Accepted build metadata and complete axiom
outputs, rather than a theorem name printed after an error, determine
which declarations passed.

Precision.lean contains actual Chebyshev cosine/recurrence identities,
interior bound, closed form and exterior growth; genuine finite-series
perturbation and dyadic-floor inequalities; a finite cosine-average bound;
actual measure-space tail Cauchy-Schwarz; Gaussian polynomial L2
integrability; full-measure central/complement integration; and risk/word
budget arithmetic. These are not simulated real integrals.

Machine.lean proves the exact Clenshaw recurrence identity on the whole
real line and its coefficient-perturbation bound on [-1,1], including
both endpoints. It does not assume that a finite test away from the
endpoints establishes numerical stability.

Written assembly remains: discrete cosine orthogonality and polynomial
reproduction; the finite complex Taylor remainder and operator-norm
interpolation estimate; uniform Gaussian moment growth and its tail
specialization; computable absolute-error coefficient generation;
composition with the full original encoder and risk quantifiers; all-
small-scale degree/bit asymptotics. The explicit central/complement
and tail integral components are compiled, not all their specialized
probability inputs and operational packaging.

For the finite-word model, the identification of each actual rounding
residual as a coefficient perturbation, the U-polynomial/derivative
sum bounds, the integer overflow envelope and physical front-end
contract remain written/interface steps. Actual Clenshaw algebra and
perturbation control are compiled. Python range checks and high-precision
risk calculations do not certify an external ADC or machine-code compiler.

All inherited declarations are rerun from pinned source but are not
counted as new. The original arbitrary-encoder Fourier converse's
unformalized assembly remains as recorded at the baseline. No missing
Antigravity receipt, real RF recording or learned host result is filled
by this mathematical stage.

## Probe follow-up

Probe.lean checks a finite transcript-capacity consequence from an explicit
key-factorization hypothesis, the ACTUAL finite Euclidean one-hot loss and
posterior-mean identity, uniform-cell moments and source-prior weighting,
strict support/gain conditions, and actual normalized interval moments.
It also proves the real measure integral identity for an isotropic task
law with stated integrability/covariance hypotheses, plus zero-square-loss
transfer between absolutely continuous feedback laws. These components
are not merely fits to finite simulations.

Still written: the specialized deepest-node reconstruction for every tree
and selected node set; the continuous cube's product-measure covariance
assembly; the Bayes conditioning interpretation; the noisy-oracle simulation
argument; Gaussian sign/tail bounds, the adaptive FIRST-error union bound,
and positive-likelihood equivalence of finite adaptive Gaussian transcripts.
Thus neither the full adaptive/preselected protocol theorem nor the all-
directions impossibility is a single end-to-end Lean theorem. Explicit
hypotheses in the component lemmas are not replaced by invented axioms.

check_tree_probes.py is an executable independent regression of the actual
node/sign key, exact finite transcript counts, a minimal separating probe,
and the call-budgeted controllers. Its noisy trials are Monte Carlo, unlike
the full-Hermite source-reader risk calculation in check_precision.py.
The two kinds of evidence must not be merged or described interchangeably.
