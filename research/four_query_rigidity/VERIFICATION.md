# Actual verification, versions, and limits

Fixed input: 5396999567076eea25ea9a7e5d99c20fbb5f5cf9, tree
9d6a0f37e4fc44664c6c89d4411178b8e9494064. Remote head was read before
creating a separate worktree at `/workspace/scratch/942faac06ec6/em-floatformer-four-query`.
New branch: `research/phase2-four-query-rigidity`; no prior branch is written.

Lean 4.24.0, compiler 797c613eb9b6d4ec95db23e3e00af9ac6657f24b;
Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7. Each build log includes
the full dependency manifest, axiom lists and produced .olean hashes.

## First milestone: actual commands, 2026-11-29 UTC

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
set -o pipefail
./research/four_query_rigidity/check.sh \
  /workspace/scratch/942faac06ec6/tooling/mathlib4 2>&1 | \
  tee research/four_query_rigidity/evidence/lean-stage1-final.log
python3 -B research/four_query_rigidity/check_pairs.py > \
  research/four_query_rigidity/evidence/pair-check.json
```

Both exited 0. AliasPair.lean contains 13 new declarations; the five
unchanged imported modules contribute 51 inherited declarations. All 64
axiom lists are exactly `[propext, Classical.choice, Quot.sound]`. The
successful log has no sorryAx; there are no custom axioms or admitted
proofs in the new source. Full lists are in `evidence/AXIOMS-stage1.txt`.

The first failed build is retained as `lean-stage1-attempt1.log`. It exposed
modular normalization, multiplication of a known equality before nlinarith,
and a missing NNReal notation scope. Its sorryAx outputs are failed
attempts, never proof evidence. The corrected full build passed. Remaining
messages are linter warnings, not compiler errors.

Actually checked: Dirichlet existence for each a in [0,1] with finite p,q
ranges; the quantitative sqrt(2)-1 approximation lower bound using an
actual nonzero integer norm; signed real-floor residue invariance; W,
target and sensor identities; the actual exponential Taylor remainder;
noise-scale mean closeness and answer separation; actual Gaussian density
lower bound; squared-loss and final integral-budget arithmetic.

Still written: existence and derivative of the inverse F used in the map;
the positive-mass set and its measure; measurability and injectivity of
the piecewise message-preserving transformation; its Jacobian and density
comparison; integration of Gaussian overlap; conditional risk and seed
averaging; the entire operational risk theorem and the eventual small-r
conditions. These are explained in PAIRED_STATE_PROOF.md, not hidden in a
custom axiom or labeled as a complete Lean theorem.

The numerical entry uses Python 3.12.14, standard-library Decimal with
100 digits, seed 2026112905, and r=2^-80,2^-100,2^-120. It checks 2,100
feasible continuous-state pairs, including action 0,1, the fourth query,
rational actions and random actions. Every full cache matches exactly in
the finite computation, every tested mean difference is <=2sigma and
every target difference is >=sigma/4. This finite evidence does not prove
the positive-mass converse or an asymptotic coefficient. No GPU, host model
or real-recording replay was run.

## Publication

Git CLI read access works; write transport uses the authorized GitHub
Git-object tools as in the parent stage. Commit locally, create exactly
the same tree and check its SHA, then create only the new branch. Later
updates use an expected-head lease and force=false. Verify remote refs,
fetch and compare complete trees before aligning this own worktree.
