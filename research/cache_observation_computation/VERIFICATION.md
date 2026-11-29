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
the complete public entry point was rerun. Only the final log certifies the
current sources. The old A1/A2 audit was inherited, not repeated as new work.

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
