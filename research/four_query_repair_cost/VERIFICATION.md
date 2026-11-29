# Actual verification and remaining formalization

Fixed baseline 3637bf1bb6d3f6bf412e171023f99cbec2c6d4ff, tree
69df91c780d05a468f7a8d967b1b399744dcd5de. New worktree:
/workspace/scratch/942faac06ec6/em-floatformer-repair-cost.
Only new branch research/phase2-four-query-repair-cost is written.

Lean 4.24.0, compiler 797c613eb9b6d4ec95db23e3e00af9ac6657f24b;
Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7. Full dependency manifests,
axiom lists, compiler messages and .olean hashes are in the build logs.

## Stage 1 commands actually run, 2026-11-29 UTC

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
set -o pipefail
./research/four_query_repair_cost/check.sh \
  /workspace/scratch/942faac06ec6/tooling/mathlib4 2>&1 | \
  tee research/four_query_repair_cost/evidence/lean-final.log
python3 -B research/four_query_rigidity/check_repairs.py > \
  research/four_query_repair_cost/evidence/inherited-upper-check.json
```

Both exited 0. The successful Lean log was then renamed
`lean-stage1-final.log` to preserve it before the next extension.
13 new declarations in FiberCost.lean passed, alongside 73 unchanged
inherited declarations. All 86 printed axiom lists are exactly
`[propext, Classical.choice, Quot.sound]`. There is no sorryAx in that
successful log and no custom mathematical axiom in the new source.

The first attempted build had one redundant `ring` after `field_simp`
had already closed a goal, producing a compiler error. Its full log is
retained as `lean-attempt1.log`; its sorryAx is failed evidence, not proof.
Removing the redundant tactic and adding the actual W-bin lemma was
followed by a full successful entry-point run. Inherited style warnings
are harmless and are not described as new findings.

## Actually checked versus written

Kernel checked: exact signed floor-residue differences; exclusion of a
nonzero alias on the exact irrational target line; the actual continuous
ordered target-fiber diameter, using F and the cache residues; actual W-bin
nuisance-slice width; Lebesgue target-band integral given the fiber cap;
fiber-volume arithmetic; observation-window cancellation; good-event and
complete-message counting; finite-alphabet sum for arbitrary labels; the
critical 1/8 exponent identity.

Still written: swapping the ordered fiber to the full diameter statement;
Borel set construction and Fubini/change of z to T; the joint density cap
and its use with the Gaussian envelope; Markov and seed averaging; finite
cache cardinality; eventual finite-scale conditions and full asymptotic
limit. The existing upper construction retains its previous partial Lean
coverage. No end-to-end operational theorem is mislabeled as kernel proved.

The upper construction was rerun unchanged through its original Python
entry point: Python 3.12.14, standard-library Decimal at 100 digits, seed
2026112906, 7,200 one-read refined-label outputs and 18,000 two-read outputs.
The JSON exactly matches the parent's recorded output. It confirms the
inherited implementation, not the new lower bound. No lower-bound Monte
Carlo fit, finite-color extrapolation, GPU training or real-recording run
is used. The old cache-failure simulation was not rerun.

## Publication method

Commit locally; use the authorized GitHub Git-object tools to create the
exact same tree and verify its SHA before creating a new commit. Create
only the new research branch, and use an expected-SHA lease with force=false
for later updates. Fetch and compare complete trees and protected heads.
Git CLI read access is available; prior turns established absent CLI push
credentials, so no repeated credential changes are attempted.


## Stage 2: actual broader-retention extension

After the first milestone was remotely verified, the same environment ran:

```bash
set -o pipefail
./research/four_query_repair_cost/check.sh \
  /workspace/scratch/942faac06ec6/tooling/mathlib4 2>&1 | \
  tee research/four_query_repair_cost/evidence/lean-extension-attempt1.log
python3 -B research/four_query_repair_cost/check_core_code.py > \
  research/four_query_repair_cost/evidence/core-code-check.json
```

Both exited 0. The extension passed on its first build; its successful log
is retained as `lean-extension-final.log` without another unnecessary run.
There are now **20 new declarations**, FiberCost 13 and ZCoreRetention 7,
plus 73 inherited declarations. All 93 axiom lists contain only
propext, Classical.choice and Quot.sound; no sorryAx occurs in the
successful logs. Full outputs are in `evidence/AXIOMS-final.txt` and the
build log. `evidence/build-final.json` records source hashes and versions.

The seven additional kernels prove the actual reflected Gaussian density
identity and full nuisance integral equal to one, one-message and total
count arithmetic, nearby-anchor parity uniqueness, closeness of s from
the two full fine indices, and exact anchor recovery using those indices
plus one parity bit. The new upper-code source was run through its actual
entry point at r=2^-20,2^-80,2^-120: 1,158 states and 6,948 real-query
outputs, including exact and nearby anchor boundaries and signed B bins.
All anchors were recovered and all checked errors were <=r/4. Decimal
precision was 100 digits, seed 2026112907, Python 3.12.14.

Still written in the broader theorem: source-density domination before
extending the v integral, Fubini/Tonelli with the complete message cells,
conversion of the fiber diameter to the complete success mass, Markov
and seed averaging, finite alphabet counts and the operational O(1)
upper/lower theorem. The integral identity and upper-code kernels are
real Lean theorems; the assembled coding theorem is not represented as
an end-to-end checked declaration. The unrestricted four-query conjecture
and the next matrix/period-family experiment are unproved.

No source files from previous research directories were changed. The
inherited upper check is an implementation reproduction, not a rerun of
the old cache-failure research or new lower-bound numerical evidence.
