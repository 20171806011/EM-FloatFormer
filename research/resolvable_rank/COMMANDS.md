# Exact reproduction

Run from the repository root of this branch. The original cloud paths were:

```bash
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
bash research/resolvable_rank/check.sh /workspace/scratch/942faac06ec6/tooling/mathlib4
python research/resolvable_rank/check_experiment.py
python research/resolvable_rank/check_approximation.py
python research/resolvable_rank/check_boundaries.py
```

Portable prerequisite: Lean 4.24.0 (commit
797c613eb9b6d4ec95db23e3e00af9ac6657f24b) and a Mathlib checkout exactly at
f897ebcf72cd16f89ab4577d0c826cd14afaafc7. Pass that checkout to check.sh.
The script fetches the pinned Mathlib binary cache through lake, then compiles
fresh project .olean files; it never reuses previously accepted project builds.
Full package revisions are printed from Mathlib's lake-manifest.json in the log.
Python numerical regressions used 3.12.14 and NumPy 2.3.5 (no SciPy dependency).

Actual final build command:

```bash
bash research/resolvable_rank/check.sh /workspace/scratch/942faac06ec6/tooling/mathlib4 > research/resolvable_rank/evidence/lean-main-accepted.log 2>&1
python research/resolvable_rank/check_experiment.py > research/resolvable_rank/evidence/experiment.json
python research/resolvable_rank/check_approximation.py > research/resolvable_rank/evidence/approximation.json
```

Intermediate commands with KEEP_STAGE=1 and direct lake env lean reruns are
listed in evidence/build-history.json. They are development attempts, not the
acceptance entry. Full failed axiom/error output is preserved transparently.
Publication uses a new branch only, exact tested Git-tree equivalence, then
independent git fetch. Baseline and protected old-head snapshots are in evidence.

Boundary extension final acceptance uses the same entry:

```bash
bash research/resolvable_rank/check.sh /workspace/scratch/942faac06ec6/tooling/mathlib4 > research/resolvable_rank/evidence/lean-final-accepted.log 2>&1
python research/resolvable_rank/check_boundaries.py > research/resolvable_rank/evidence/boundaries.json
```

`lean-main-accepted.log` remains the actual first-stage acceptance; the later
log includes Boundary.lean as well. The source version of check.sh is unchanged.

Subsequent Chebyshev suggestion, independent additional entry (the preceding
entry and its accepted source hashes are unchanged):

```bash
bash research/resolvable_rank/check_chebyshev.sh /workspace/scratch/942faac06ec6/tooling/mathlib4 > research/resolvable_rank/evidence/lean-chebyshev-accepted.log 2>&1
python research/resolvable_rank/check_chebyshev.py > research/resolvable_rank/evidence/chebyshev.json
```

It prints the same complete dependency manifest and 13 additional axiom outputs.
Together with the earlier 53 outputs, 46 are new and 20 inherited. Failed
Chebyshev development snapshots/logs are retained and not counted as proofs.
