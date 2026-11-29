# Actual verification and formalization boundaries

Input commit acf03eacdabb4c5337b425031281f5820259e715, tree
cb901df12ce0448eb03c22ba65903dab57e9e075. Its remote branch was fetched and
matched before a NEW worktree and branch were created:

- worktree `/workspace/scratch/942faac06ec6/em-floatformer-continuum-risk`
- branch `research/phase2-continuum-risk`

The old worktree was checked clean. The new path contains only this
checkpoint; previous source files were not edited. `remote-before.txt`
records all11 protected heads (main plus10 earlier phase2 research heads).

## Versions and commands actually run

Lean4.24.0, compiler797c613eb9b6d4ec95db23e3e00af9ac6657f24b.
Mathlibf897ebcf72cd16f89ab4577d0c826cd14afaafc7.
Python3.12.14; SciPy1.17.0; Decimal110 digits; seed2026112917.
The complete Lean dependency manifest and every produced .olean hash are
in the successful log. `build-manifest.json` contains source/evidence hashes.

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
bash research/continuum_risk/check.sh \
  /workspace/scratch/942faac06ec6/tooling/mathlib4 \
  > research/continuum_risk/evidence/lean-attempt5.log 2>&1
python3 -B research/continuum_risk/check_codec.py \
  > research/continuum_risk/evidence/codec.json
```

Both exited0. `lean-final.log` is a BYTE-IDENTICAL archival copy of the
successful attempt5, not a different unexecuted command. The user-facing
entry point recompiles the unchanged Curvature module and every new Lean
file in a fresh temporary root. It rejects a compiler failure or sorryAx.

There are36 declarations in this stage's five Lean files plus14 unchanged
inherited Curvature declarations. All50 full axiom outputs are preserved
in `AXIOMS.txt`, each exactly `[propext, Classical.choice, Quot.sound]`.
No custom axiom, admitted proof or native_decide is used. These36 are a
count of declarations in the new files, not36 novel operational results;
SharedAction explicitly credits the inherited equal-action/nuisance kernels.

Attempts1--3 failed and are retained as unsuccessful development evidence;
their sorryAx outputs are NOT proofs. Attempt4 passed a32-declaration
subset. Attempt5 includes the four additional generalized-density/action
kernels and is authoritative. Remaining messages are linter warnings.

## Checked scope versus written scope

| File | Declarations actually kernel checked | Still written or explicitly unproved |
|---|---|---|
| Geometry /8 | True nonlinear sensor-target identity, actual exponential remainder, noise-scale mean bound, continuous crossing interval and exact integral, rectangle criterion, critical-scale algebra | Choice of actual pair measure from a general encoder; no such choice is asserted universally |
| GaussianPair /8 | Actual Gaussian densities at fixed and variable radii; common subdensity; weighted square loss; fully integrated two-Gaussian lower bound onR; pair-gap arithmetic | Representation of a complete protocol as these density integrals and seed/source assembly |
| PairBudget /5 | Actual arbitrary-measure marginal domination and energy budget; finite row/column budget; common-query extraction; final risk constant | Constructing conditional-cell products, Tonelli for the full query/source/seed kernel, applying hypotheses to old first-cover assignments |
| Escape /6 | Exact branch coordinates and target shift; a=0 separation; nearest branch and quantized target bounds; ONE explicit common hard query for every anchor | Inverse-F existence/Jacobian, fixed positive source mass, full cache/decoder measurability, Gaussian tails, bit count and eventual asymptotics |
| SharedAction /9 | Actual F endpoint strips/diameters, Gaussian nuisance integral, bounded noise observation, message-count algebra, common-submeasure good mass, actual action-to-mean distance, positive-mass budget algebra | Markov, endpoint area integration, full common-submeasure/source/seed assembly, logarithmic corollaries |

Clipping makes the finite integral assumptions in the Gaussian and marginal
lemmas automatic for measurable protocols in the bounded target model;
that operational clipping/assembly is explained inPROOF, not hidden in a
custom axiom. The complete research theorems are WRITTEN proofs with these
formal kernels. They are not advertised as end-to-end Lean theorems.

## Original-interface numerical reproduction

The actual entry separates `encode(state)`, `action(message,query)`, one
`observe(state,action,noise)`, and `decode(message,query,observation)`.
The action/decoder receive no raw state. A sensor-call counter enforces
exactly one read, even in the direct fallback where it is ignored.
The sampled source points are continuous points of the ORIGINAL compact
domain, with boundary/short-anchor cases; they are not a substituted finite
source in the mathematical proof. Numerical sampling is not an estimate
of the entire source-law risk.

At r=2^-64,2^-80,2^-96, all15,624 guarded state/query/noise tests passed.
All54 constructed continuous pairs have the SAME full cache. Maximum
checked answer error/r was0.015427 or less, below Delta/r=1/64. Queries
include endpoints, irrational constants, generic directions and the same
explicit hard t* used for every message. Positive and negative guard edges,
normal-tail threshold values and source/quantizer boundaries are exercised.
The analytic upper-risk formula was also evaluated at these scales.

A separately labelled SciPy quadrature gives the optimal risk when an
oracle reveals an exact equiprobable pair. It is a diagnostic with EXTRA
information, not a numerical Bayes calculation for the full actual cell.
The same-query risk/r^2 is enormous under a=t, consistent with the written
positive-mass theorem. The guard-code success uses a=0. Numerical values
are not interval-certified real arithmetic and do not prove an exponent.

The encoder has coefficient9/8; these tests do NOT exhibit a sub-one code.
No GPU/model training or real-waveform replays were performed. No field,
Liouville or old code result was rerun as a new claimed discovery.

## Remaining research blockers, not environment blockers

We do not know how to force positive action-eligible fractional matching
mass for every low-budget continuum encoder. In particular unused pattern
candidates need not survive actual message assignment, and selected actions
can evade the tangent crossing windows. The complete unrestricted interval
is still[7/8,1]. A meaningful next certificate task and its negative control
are specified inNEXT_TASK. There were no unresolved permission or build
blockers in this checkpoint.
