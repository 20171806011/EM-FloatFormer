# Actual verification and formalization boundary

## Isolation and versions

Parent remote commit: c1cac030e44977b923accfd86cb7fd83c2b573c2, tree
23e2ab13da4f7158beb9ca22c901349872f28804. A separate worktree was created
at `/workspace/scratch/942faac06ec6/em-floatformer-continuum` on new branch
`research/phase2-one-read-continuum`. No previous branch is modified.

Lean 4.24.0, compiler commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b.
Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7. The full dependency
manifest and axiom outputs are preserved in each build log.

## Stage 1 commands actually executed, 2026-11-29 UTC

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
set -o pipefail
./research/one_read_continuum/check.sh \
  /workspace/scratch/942faac06ec6/tooling/mathlib4 2>&1 | \
  tee research/one_read_continuum/evidence/lean-stage1-final.log
python3 -B research/one_read_continuum/check_grid.py > \
  research/one_read_continuum/evidence/grid-check.json
```

Both entry points exited 0. **15 new declarations** passed (8 in Affine,
7 in Grid), plus the unchanged Curvature/Gaussian/TwoReads dependencies
(36 declarations). Every printed axiom list is
`[propext, Classical.choice, Quot.sound]`. There is no `sorryAx` in the
successful log and no custom mathematical axiom in the sources. Dependencies
are compiled to import existing kernels, not presented as new research.

The first attempt failed on the syntactic normalization of `-beta*a`
versus `-(beta*a)` in `small_action_coefficient`; its log is retained as
`lean-stage1-attempt1.log`. Its failed declaration printed `sorryAx` and
is **not proof evidence**. An explicit rewrite fixed it, and the whole
entry point was rerun. Style warnings in the inherited TwoReads module
and one new sequencing warning are harmless linter warnings.

Grid.lean checks exact integer residue arithmetic, the real lattice
spacing, target quantization, strict coarse-noise guard, nearest-candidate
selection, tail-risk arithmetic and bit-count algebra. Affine.lean checks
the actual Gaussian risk integral, uniform small-action coefficient,
expanding perturbed F_delta, successful endpoint/s/z strips, and Markov
arithmetic. Full finite code counting, Gaussian tail invocation, clipping,
Markov and seed averaging, source-measure integration and the operational
bit theorems remain **written proofs**, not end-to-end Lean theorems.

The standard-library Python check uses seed 2026112903, Python 3.12.14,
r=2^-12,2^-20,2^-28 and Q=1,3,16. It checks 82,800 sampled source/query
readings and 1,656 boundary/guard-endpoint readings. All guarded decodes
selected the correct lattice alias; sampled per-query risks were below
r^2. These finite checks do not replace a tail proof or establish a
continuous-query rate. No GPU or real-recording replay was performed.

## Publication method

The prior turn established the absent Git CLI push credential. Publish
through the authorized GitHub Git object tools: create a tree with exactly
the committed new contents, check its SHA equals the local Git tree,
create a commit on the fixed parent, and create only the independent
branch. Later updates use an expected-SHA lease and `force=false`.
Verify via `git ls-remote`, fetch, and identical-tree checks. API commit
metadata may differ from the local commit, but the delivered tree must
match. Full remote receipts are reported after each stage; main and all
prior research heads are checked without modification.


## Stage 2 commands actually executed, 2026-11-29 UTC

The same environment exports above were retained. The final full entry
point was executed as follows (the status line is also observed by the
calling process):

```bash
set -o pipefail
./research/one_read_continuum/check.sh \
  /workspace/scratch/942faac06ec6/tooling/mathlib4 2>&1 | \
  tee research/one_read_continuum/evidence/lean-final.log
lean_exit=$?
printf 'Lean entry point exit: %s\n' "$lean_exit"
exit "$lean_exit"
```

The numeric entry point was separately executed:

```bash
python3 -B research/one_read_continuum/check_three_queries.py > \
  research/one_read_continuum/evidence/three-query-check.json
```

Final results: exit 0, **33 new declarations** (Affine 8, Grid 7,
Piecewise 10, QueryArithmetic 8), plus 36 inherited declarations. All 69
printed axiom lists are exactly `[propext, Classical.choice, Quot.sound]`.
The complete lists are in `evidence/AXIOMS.txt`; the full manifest,
compiler output and .olean SHA256 hashes are in `evidence/lean-final.log`.
`evidence/build-receipt.json` ties the successful run to source hashes.
There is no sorryAx in that final log and no custom axiom in the new source.

Stage 2 attempt 1 failed only because adjacent `|beta|*` was parsed as
an unintended token after importing measure notation. Its log is kept as
`lean-stage2-attempt1.log`; declarations carrying sorryAx there are failed
attempts, not proof evidence. Spaces fixed that parser error. Attempt 2
passed all declarations, including the subsequently added actual Gaussian
band lemma; its full output is also retained. The final run above provides
a fresh explicit exit-status receipt for the exact archived sources.
Remaining messages are style or unused-hypothesis linter warnings.

| File / count | Actually kernel checked | Still written, not end-to-end formalized |
|---|---|---|
| Affine.lean / 8 | Actual Gaussian squared-risk integral; action coefficient bound; uniform F_delta expansion under small affine perturbation; endpoint/s/z strip geometry; probability arithmetic | Conditional Markov, full source measure, arbitrary coding cells and seed averaging, message counting, operational coefficient 1 |
| Grid.lean / 7 | Exact integer residue and real lattice identities; target error; strict guard; nearest-candidate implication; risk and count algebra | Explicit quantizer cardinality, tail application, clipping, complete measurable encoder/decoder and asymptotic limit |
| Piecewise.lean / 10 | Continuous line-band diameter and Lebesgue volume; bounded-density integral and actual Gaussian band bound; slope threshold, transfer to mean, remaining-mass arithmetic, K^4 algebra; finite cache-times-weight count | Variance substitution and density simplification, conditional-risk Markov, finite unions, existence of a low-slope active formula, source integration, full K-dependent bit bound and ReLU corollary |
| QueryArithmetic.lean / 8 | Exact three-target coordinate identities; common and scaled periods; three quantization bounds; spacing; no common period at an irrational fourth query; actual irrationality and interval membership of sqrt(2)-1 | Finite code assembly and counts, risk and clipping, three-query operational 7/8 theorem; any positive-mass risk consequence at a fourth query |

The existing joint 7/8 converse is inherited as a written theorem with
its parent's explicitly partial formalization. This stage does not
upgrade its Fourier/measure steps to a complete kernel proof.

The three-query implementation uses seed 2026112904, Python 3.12.14,
r=2^-12,2^-20,2^-28 and tau=0.001,sqrt(2)-1,0.5,0.999. It checks 72,000
sampled source/query readings and 864 source-corner/guard-endpoint readings.
All guarded decodes selected the intended alias, including signed B and
near-endpoint tau. The largest sampled per-query MSE/r^2 was
0.02133389564386159. Floating arithmetic is used only for this check;
the exact irrationality and coordinate identities are Lean statements.
Neither this simulation nor the lattice obstruction proves the bold
four-query conjecture. No fourth-query risk simulation is claimed.

No GPU, new recording experiment, learned weight-patch experiment, general
SiLU-reader theorem, or end-to-end formal coding theorem was completed.
The finite-alias fourth-query task and unrestricted continuum rate remain
open as specified in NEXT_EXPERIMENT.md.
