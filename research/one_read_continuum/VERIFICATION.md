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
