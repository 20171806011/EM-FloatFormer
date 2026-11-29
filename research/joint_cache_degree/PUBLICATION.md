# Published stages and reproducibility receipt

Repository: https://github.com/20171806011/EM-FloatFormer
Independent branch: research/phase2-joint-cache-degree
Fixed baseline: 26ad918a6271e9748bd0c623c00ce19a00f9e77a

1. First stage, redesigned family and full Gaussian reader tests:
   d990eb376e45fe096c40c8fbcaa8180dea787523
2. Second stage, arbitrary-encoder degree frontier and formal coverage:
   0db9297a133d1ed1e62dda1fa95e8821bb18fbe3
   Tree: 4c3514b19e5194701c34a18ffcfa39be3400bbfe

The second commit's parent is the first; the first's parent is exactly
the baseline. GitHub API commit/tree/changed-blob identities and an
independent git fetch agree with the locally compiled tree. All 50 old
remote heads, including main, A1/A2 and earlier phase2 work, remain exactly
at their initial SHAs. Only the new branch is added. Every baseline diff
path lies under research/joint_cache_degree. See evidence/publication.json
and the before/after ref snapshots. This final archival commit adds only
publication metadata and its checksum manifest; it changes no mathematics,
Lean or numerical entry point. Its remote head is verified after push.

## Reproduce the actual accepted entry points

From the repository root, with Lean 4.24.0 and a Mathlib checkout fixed
at f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```bash
bash research/joint_cache_degree/check.sh /absolute/path/to/pinned/mathlib4
python3 research/joint_cache_degree/check_joint_reader.py --cert-only
python3 research/joint_cache_degree/check_joint_reader.py --dps 500
python3 research/joint_cache_degree/check_joint_reader.py --dps 700 --case 0
python3 research/joint_cache_degree/check_spectral_tail.py --powers 18 19
sha256sum -c research/joint_cache_degree/evidence/SHA256SUMS
```

The actual environment, versions, commands, outcomes, complete axiom
outputs and scope are in VERIFICATION.md and evidence/final-build.json.
The manifest checks every payload file in this directory except itself.
It does not hash untracked Python bytecode or any unrelated worktree.

No environment or write-permission blocker remains. Remaining verification
work is mathematical: the full Fourier/measure/protocol assembly is written
but not end-to-end Lean. Finite coefficient precision and execution
stability are new open questions, not established by the high-precision
regression. Historical RF/host/Antigravity records were not regenerated.
