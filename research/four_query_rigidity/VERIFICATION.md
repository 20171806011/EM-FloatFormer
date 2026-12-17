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


## Follow-up stage: repairs, actual commands and results

After remotely verifying the first checkpoint, the same environment ran:

```bash
set -o pipefail
./research/four_query_rigidity/check.sh \
  /workspace/scratch/942faac06ec6/tooling/mathlib4 2>&1 | \
  tee research/four_query_rigidity/evidence/lean-final.log
python3 -B research/four_query_rigidity/check_repairs.py > \
  research/four_query_rigidity/evidence/repair-check.json
```

Both exited 0. The final entry point compiled **22 new declarations**
(AliasPair 13, Repair 9), plus 51 inherited declarations. All 73 printed
axiom lists are `[propext, Classical.choice, Quot.sound]`, with no sorryAx
in the successful final log. `evidence/AXIOMS-final.txt` preserves every
list, and `evidence/build-final.json` records the exact source hashes,
versions, observed exit codes, command and full-log hash. All dependency
versions and .olean output hashes are also in the full log.

Two unsuccessful follow-up attempts are preserved separately. Attempt 1
failed on an absolute-value rewrite inside convex quantization. Attempt 2
failed on function equality between F 1 and id+exp in the actual Lipschitz
proof. Both were corrected explicitly, with full entry-point reruns.
The final two-read guard includes the r/8 coordinate quantization error;
there is no omitted rounding allowance in that checked guard. Failed
sorryAx outputs are never counted as verified declarations.

| Module | Kernel-checked part | Written steps still outside complete formalization |
|---|---|---|
| AliasPair / 13 | Actual Dirichlet theorem with range bounds, quantitative quadratic irrationality, signed floor residues, cache/target/sensor identities, exponential remainder, Gaussian density, pair-risk and integration-budget algebra | Inverse F map, positive source mass, piecewise measurability and injectivity, Jacobian/change of variables, overlap integration, seeds and operational fixed-cache risk theorem |
| Repair / 9 | Actual F 3-Lipschitz theorem using the derivative and mean value theorem, alias unrolling, anchor guard, convex quantization, two-read coordinate/guard estimates, both risk budgets and storage algebra | Projection, finite quantizer assembly, Gaussian tails, full operational decoders, bit counts and asymptotic slopes |

The repair check uses standard-library Decimal at 100 digits, seed
2026112906 and r=2^-20,2^-80,2^-120. It checks 7,200 one-read refined-label
outputs and 18,000 two-read old-cache outputs. Six real questions include
0,1/2,1,sqrt(2)-1 and two further fractions. Tests include both one-noise
guard endpoints, all nine two-noise guard corners, and sampled Gaussian
values. Every guarded alias was recovered; largest checked absolute
error/r was below 1/4. These checks are not proofs of tail probabilities,
minimal repair bits, or an unrestricted four-query rate.

The returned .olean objects are produced in an isolated temporary build
directory; their hashes are preserved and the reproducible source/entry
point is the deliverable. The original A2 and joint 7/8 operational results
retain their parent's partial formalization status. No GPU, host training,
feedback-learned patch or real-recording experiment was run.
