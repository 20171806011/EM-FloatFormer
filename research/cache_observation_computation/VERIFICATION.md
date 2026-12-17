# Verification record

## Fixed baseline and isolation

Remote parent: `351a81fa0d52368e49cdbe429cf47b0cb2b4d0f4`, on
`research/phase2-a2-curvature-gaussian`. New independent worktree:
`/workspace/scratch/942faac06ec6/em-floatformer-coc`.
New branch: `research/phase2-cache-observation-computation`.
No main or earlier research branch is modified.

## Stage 1 actual build, 2026-11-29 UTC

Lean 4.24.0, compiler commit
`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`.
Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.
The complete dependency manifest and all axiom output are in
[evidence/lean-stage1-final.log](evidence/lean-stage1-final.log).

Actual command from the new worktree:

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
set -o pipefail
./research/cache_observation_computation/check.sh \
  /workspace/scratch/942faac06ec6/tooling/mathlib4 2>&1 | \
  tee research/cache_observation_computation/evidence/lean-stage1-final.log
```

Exit status **0**. The script checks the pinned Mathlib HEAD, obtains the
exact import caches, compiles the inherited Curvature module as a dependency,
then compiles every new `.lean` file and prints each theorem's axioms.
All **9 new declarations** and the **14 inherited dependency declarations**
passed. Their complete axiom lists are `[propext, Classical.choice,
Quot.sound]`; no `sorryAx`, custom mathematical axiom or unchecked theorem
is used. Three linter warnings (an unused gap hypothesis and two sequencing
style warnings) do not affect kernel checking.

The first attempt exited 1: division normalization in `transfer_residual`
and unfolding both definitions in separate branches of `alias_identity`
failed. Its log is deliberately retained as
`evidence/lean-stage1-attempt1.log`; the failed declarations printed
`sorryAx` and **are not proof evidence**. Both scripts were corrected and
the complete public entry point was rerun. Only that stage's final log certifies its checkpoint sources; the current
extended sources are certified by `evidence/lean-final.log` below. The old A1/A2 audit was inherited, not repeated as new work.

## Coverage

`JointNoiseCurvature.lean` checks actual real-variable kernels: bounded
Gaussian-realization difference, endpoint residual, exponential Lipschitz
bound, residual transfer, uniform action-gap bounds, covering algebra,
7/8 logarithmic identity, and exact alias identities.

The new **operational lower bound is a written theorem**, whose Fourier
incidence dependency, measurable cell/seed handling, Markov coupling,
boundary-band measure and Tonelli assembly remain outside Lean. The parent
supplementary Fourier route is audited in writing only. Formalizing those
analytic steps remains a real gap; the nine checked lemmas are not presented
as a full formalization of the bit theorem. The point-pair alias invalidates
a proposed pointwise codec proof, not an average-risk theorem by itself.

There was no GPU training, real-I/Q rerun, or numerical claim of an optimal
slope. The research entry point tested was the shell/Lean command above.

## Publishing method

The previous turn established that this environment has no Git CLI push
credential; the authorized GitHub connector can publish Git objects.
For each checkpoint, construct the tree from the local committed files,
assert its SHA equals the local Git tree, create a commit on the exact remote
parent, then create/update only the independent research branch (updates
use an expected-SHA lease and `force=false`). Verify with `git ls-remote`
and fetch the remote commit. API and local commit metadata can differ;
tree equality establishes identical delivered contents. Remote receipt
SHAs are recorded in the next checkpoint or final response, avoiding a
self-referential commit hash inside the commit itself.


## Final Stage 2 build and source checks, 2026-11-29 UTC

The first checkpoint was published as `65ef48a38abdbcfe70727b3e72a4e4adfc3db7b1`
before this stage. Using the same pinned Lean/Mathlib/manifest, the actual
final command was:

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
set -o pipefail
./research/cache_observation_computation/check.sh \
  /workspace/scratch/942faac06ec6/tooling/mathlib4 2>&1 | \
  tee research/cache_observation_computation/evidence/lean-final.log
python3 -B research/cache_observation_computation/check_research.py > \
  research/cache_observation_computation/evidence/numeric-stage2.json
python3 -B research/stage3b_math/C/check_c.py > \
  research/cache_observation_computation/evidence/source-readout-check.json
python3 -B research/stage3b_math/B/check_b.py --repo-root . > \
  research/cache_observation_computation/evidence/source-transport-check.json
```

All four entry points exited **0**. The final Lean run compiled **43 new
statements** across four files and 14 unchanged dependency statements.
The complete axiom output is in [lean-final.log](evidence/lean-final.log),
including the full dependency manifest and `.olean` SHA-256 values.
Every listed axiom set is a subset of `[propext, Classical.choice,
Quot.sound]`; `transported_cache_necessary` uses no axioms, and the finite
seed checks use smaller subsets. There is no `sorryAx` in a successful
final build. No `axiom` command or `sorry` is used in the new Lean sources.
Linter style/unused-hypothesis warnings remain; they are not kernel errors.

| File | Checked declarations | Kernel coverage | Written steps still outside Lean |
|---|---:|---|---|
| JointNoiseCurvature.lean | 10 | Observation band, endpoint residual, actual exponential Lipschitz/alias gap, transfer, gap-uniform square/square-root estimates, cover algebra, 7/8 identity, exact alias identities | Fourier incidence, Markov/seed coupling, boundary area, all-code Tonelli assembly; complete single-read lower theorem |
| CellExperiment.lean | 9 | Finite pair/common-action/one-bit claims; connected circle polynomial separation/collision, square-root inverse, two-point squared risk | Uniform circle conditional reflection and average risk 1/2; general cell-experiment operational characterization and TV bound |
| TwoReads.lean | 12 | Sensor difference, integer residue lattice, unique-nearest/guard, target and risk budgets, gain-width bound, entropy-budget algebra, 3/4 identity, noisy-encoder quadratic floor kernel | Explicit quantizer and count, Gaussian tail, adaptive information chain/differential entropy, initial noisy-channel conditional independence and integration |
| FeedbackComputation.lean | 12 | Actual SiLU product, supplied-gain identity, finite-gate counterexample, bounded-state versus linear-update kernel, affine product MSE/floor, feedback equality and opposite updates, separating probe, finite-cache transport necessity, prior variance contrast | Bayesian model interpretation, random-update expectation extension, general probe-span statement, Gaussian testing error and actual host realization |

The first Stage 2 attempt (`lean-stage2-attempt1.log`) failed only on
`bounded_gain_width`, because `nlinarith` alone did not infer square
monotonicity from the product bound. It printed `sorryAx` for that failed
statement and is not proof evidence. An explicit nonnegative-square
monotonicity step fixed it. The full next run (`lean-stage2-final.log`)
passed 42 statements. Adding the actual exponential alias-gap lemma
required the final rerun above, which passed all 43. Earlier success logs
are retained as historical checkpoint evidence, not substituted for the
current complete build.

The new numerical script used Python 3.12.14, seed 2026112902, and 12,000
continuous-source samples at each of r=2^-12,2^-20,2^-28. All guarded
nearest-lattice decodes recovered the transmitted fine index; sampled
worst-question MSE/r^2 was 0.00530, 0.00520, 0.00516 respectively. No sampled
noise exceeded the guard, which is unsurprising at these scales and does
not establish a tail guarantee; the analytic tail bound is recorded
separately. Five tangent-residue collisions showed target/r ratios from
2.331 to 32.314, increasing as predicted. Circle reconstruction and SiLU
product floating-point residuals were below 1e-13 and 3e-16. These numbers
check implementation and algebra, not optimality or empirical slopes.

The original source entry points used Python 3.12.14 and NumPy 2.3.5.
Their full outputs are archived, with the exact S17 weight blob check.
See SOURCE_AUDIT.md for the matched cache/transport/readout assumptions and
missing N2/N3/N4 raw numerical receipts. Those missing files, full GPU host
inference, actual SDR replay, and complete analytic Lean formalization
were not verified. No resource or permission blocker prevented delivering
the present mathematical/code artifacts.
