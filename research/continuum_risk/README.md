# Continuous queries: actual risk, shared mass, and action freedom

Baseline: `acf03eacdabb4c5337b425031281f5820259e715`.
Independent branch: `research/phase2-continuum-risk`.
No prior branch or main is changed. This directory is a research checkpoint,
not a paper or a claim that the unrestricted continuum problem is solved.

## Now known

- **A real-risk crossing criterion.** For actual same-message state pairs
  whose two marginals are dominated by the source, crossing mass beta
  implies integral_query risk >=kappa beta sigma^3/(96h), provided the
  selected action stays within sigma/h of t on the crossing windows.
  Readers are arbitrary. With h=r^(1/4)/2 and sigma=sqrt(r), successful
  codes must have beta=O(r^(3/4)). Repeated pair counting and the common-query
  issue are resolved under these explicit hypotheses. See [PROOF](PROOF.md).
- **Why the action hypothesis cannot be deleted.** An actual continuous,
  positive-source-mass paired cache fails under a=t at ONE explicit common
  query, with risk Omega(sigma^2), yet works uniformly for all real queries
  using a=0 and a nonlinear branch reader. The identical cache costs
  coefficient9/8; this is a rigorous counterexample to an inference, not
  an improved code. The reproduction uses the complete cache/read interface.
- **A new action-spread obstruction independent of the encoder.** If the
  endpoint actions differ by at most C sigma, fixedC, coefficient1 is
  necessary even for arbitrary nonlinear readers. More generally the
  source mass p of such messages satisfies
  7 kappa_C^2 p^2<=4096*2^b*(2L+2sigma)*r^2. Constants retain their dependence
  on C. The exactly equal-action case is inherited from A2, NOT new.
  See [SHARED_ACTION](SHARED_ACTION.md).

## Excluded explanations and remaining question

A positive amount of same-message crossing mass cannot be saved merely
because each pair has a short bad-query interval. Conversely, seeing such
collisions under tangent actions does not show arbitrary chosen actions
fail. Better computation alone cannot rescue the first fixed-action
failure, but changing the experiment can; the demonstrated escape pays
extra cache for the nuisance coordinate.

The original unrestricted continuum coefficient is still only bounded
between7/8 and1. No new limit theorem is claimed. We have not proved the
crossing criterion for arbitrary first-cover assignments or general codes.
The next question is whether avoiding ALL useful fractional pair matchings
necessarily costs the missing memory. [NEXT_TASK](NEXT_TASK.md) specifies a
finite-action certificate route and its stopping condition.

## Reproduce and audit

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
bash research/continuum_risk/check.sh /workspace/scratch/942faac06ec6/tooling/mathlib4
python3 -B research/continuum_risk/check_codec.py
```

Use Lean4.24.0 and the pinned Mathlib revision in[VERIFICATION](VERIFICATION.md).
The Python program uses Decimal110 digits and SciPy1.17.0. It tests
continuous states, source/anchor boundaries,54 exact-cache pairs, eight
real queries including the shared hard query, and seven Gaussian guard
values. It is finite numerical evidence, not the risk proof.

The formal files prove the actual two-Gaussian integral bound, actual
pair-marginal no-overcounting theorem, continuous crossing geometry,
original nonlinear target/sensor identities, explicit common query, and
endpoint/action-spread kernels. Complete operational source and seed
assembly, inverse-map/Jacobian and quantizer-tail/count arguments remain
written. [VERIFICATION](VERIFICATION.md) separates every boundary; full
axioms and failed attempts are retained. [SOURCES](SOURCES.md) records which
conclusions are inherited. [PUBLICATION](PUBLICATION.md) records remote
verification after the research commit is published.
