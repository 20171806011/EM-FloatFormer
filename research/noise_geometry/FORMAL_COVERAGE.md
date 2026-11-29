# Kernel coverage, first milestone

The written noise theorem is complete under the explicit oracle model.
Its full operational theorem is NOT an end-to-end Lean theorem.

`NoiseScale.lean` has 13 printed theorem axiom reports. It checks the actual
finite-history conditional moment recursion (history dependent probabilities,
not independent Bernoulli errors), bad-count/progress relation, exponential
failure bound, natural-number ceiling/max schedule, its physical cost bound,
and direct delta confidence consequence. It also checks the algebraic Fano
consequence GIVEN the information bounds and the three-term lower combination.

Recompiled pinned baseline dependencies: `Backtracking.lean` (21 printed
statements) and `GaussianProbe.lean` (6). The latter includes the real Gaussian
MGF/tail and density/affinity integrals. These are inherited components, not
claimed as new work.

Written, not formalized here: mapping the physical Gaussian controller to the
finite-history conditional probabilities; regular conditioning and adaptive
information/KL chain rules; maximum Gaussian entropy and Fano specialization;
existence of the posterior laws; operational global patch/source composition.
The continuous source and task assumptions remain those of the baseline.

The accepted noise run is `evidence/lean-noise-final.log`. Development attempts
1 and 2 failed, and their logs/source snapshots are kept explicitly; their
`sorryAx` diagnostics are NOT accepted results. Attempt 3 accepted all 13 new
statements; the final entry-point rebuild is the authoritative complete log.
No source theorem contains `sorry`, and no native_decide or unchecked reduction
is used. Accepted outputs use only propext, Classical.choice and Quot.sound.

Numerical regression is separate: Decimal schedule arithmetic and floating
Gaussian transitions/Monte Carlo do not prove analytic tail or risk bounds.
