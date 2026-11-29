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
