# Exact formal coverage and evidence boundaries

The authoritative run is `evidence/lean-final.log`: all five files exit 0,
76 complete `#print axioms` reports. There are 49 NEW theorem statements and
27 recompiled baseline statements. Accepted results use only propext,
Classical.choice and Quot.sound (some subsets). No sorryAx, native_decide,
Lean.ofReduceBool, unexecuted source or failed build is marked proved.

| File | Printed statements | Kernel-checked scope |
|---|---:|---|
| Inherited Backtracking.lean | 21 | Real tree path/progress, baseline conditional recursion |
| Inherited GaussianProbe.lean | 6 | Actual Gaussian MGF/tail and full-line affinity identities |
| NoiseScale.lean | 13 | History-dependent moment induction; failure exponent; integer q,T ceilings/max; raw-call cost; scheduled delta confidence; algebraic lower combinations |
| Geometry.lean | 14 | Max-volume determinant coordinates; variance budget/completion; actual full Gaussian circle law; reconstruction; equality of measure-valued history recursions GIVEN equal kernels; integration and exact continuous 2D Gaussian-prior quadratic contrast |
| Locality.lean | 22 | Actual fixed C-infinity profile and flat amplitude; support/plateau/range; legal locator/action guards; signed decisions including full-volume continuous b; invisible-sign loss; finite risk gap; integrated coverage arithmetic; two-read total risk algebra |

Every new theorem declaration is listed in the accepted axiom output. An
automated extraction is in `evidence/acceptance.json`. Source byte hashes are
in `evidence/accepted-source-sha256.json`. No aggregate count includes failed
attempts or the numerical data as theorem statements.

## Complete written proofs, not end-to-end Lean theorems

- Noise: conditioning the physical Gaussian feedback controller into the
  finite-history recursion; regular posterior conditioning; entropy/Fano and
  adaptive conditional-information/KL assembly; final patch/source composition.
  `fano_depth` explicitly takes the two information inequalities as hypotheses.
- General rank-d replacement: compact maximum existence, construction of the
  spanning coordinates, and conditional independence of fresh physical blocks
  for arbitrary measurable policies. The Gaussian completion and circle law
  are actual distributional Lean statements; the general simulation has not
  been assembled into a single theorem quantifying over policies.
- Gaussian prior contrast: conjugate posterior matrix formula under adaptive
  actions and existence of a minimizing design. Lean checks the expectation
  consequence and the nontrivial 2D precision lower/attainment.
- Locality: Lebesgue union-length bound for ALL preselected continuous actions;
  posterior sign symmetry on the missed region; integration over the fixed
  x,b,h source; conditional tail/KL assembly; matched width-slice rates.
  Lean's `coverage_integral_value` is the exact antiderivative endpoint
  arithmetic, NOT a formalized measure integral.
- The joint multivariable C-infinity extension of F(t,x,b,h) at h=0 is proved
  by uniform derivative bounds in LOCALITY.md. Lean checks the smooth profile
  and scalar flat amplitude individually, NOT their shrinking-scale joint
  gluing. This is the principal remaining formalization gap in the fixed-
  source positive theorem.

These boundaries do not turn a written proof into a numerical conjecture,
but they prevent calling it fully kernel verified. The new polynomial-noise
comparison in NEXT_TASK.md IS a conjecture and is separately labelled.

## Numerical evidence and rejected development builds

Python tests exercise the actual feedback entry, entire Gaussian draws,
continuous chosen actions and counted physical measurements. They are not
proofs of universal Gaussian risk or all-action lower bounds. No Monte Carlo
rare-event absence is used to certify high confidence. Fixed-source vanishing
noise values underflow ordinary doubles, so only logarithmic budget values
are reported; that asymptotic experiment is explicitly NOT simulated.

Noise attempts 1/2 failed (source snapshots/logs retained); attempt 3 passed
13 statements. Noise-only entry rebuild passed 40 outputs. Geometry attempts
1--4 failed (source snapshots/logs retained); attempt 5 passed the original
11 statements. Locality attempt 1 passed its original 21. The final fresh
entry rebuild includes the later additions and is the sole full acceptance
log. Failed logs may contain compiler-generated sorryAx diagnostics; none
of those intermediate statements is accepted. No approval action was denied.
