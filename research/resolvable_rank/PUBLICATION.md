# Publication and verification

The work started at the remote-pinned baseline
[70eac1cf6e7fd0f55c09561b0a6e4a275080b6a8](https://github.com/20171806011/EM-FloatFormer/commit/70eac1cf6e7fd0f55c09561b0a6e4a275080b6a8)
in a separate worktree `/workspace/scratch/942faac06ec6/em-floatformer-resolvable-rank`.
Only the new branch `research/phase2-resolvable-rank` was written.

1. [77f99464c297e7cad1662de902dc3c69d79890fd](https://github.com/20171806011/EM-FloatFormer/commit/77f99464c297e7cad1662de902dc3c69d79890fd)
   archives the complete-experiment comparison, explicit approximation and closed
   rank/error loop. Its tree is ae1b2829b173d32643edc3bba7d40bcb82de7e7c.
   It was published and independently fetched BEFORE the boundary extension.
2. [d1cab446d1a9abf6887bd79d703c4ae106e0780c](https://github.com/20171806011/EM-FloatFormer/commit/d1cab446d1a9abf6887bd79d703c4ae106e0780c)
   archives finite-smoothness and loss-transfer boundaries, all 33 new component
   checks, and the next falsifiable conjecture. Its tree is
   78e3c6dca21cdfd29fc76d3aac1b9413c383bdd4.

For each stage, the GitHub API tree was required to match the exact tested local
Git tree, then API commit/parent/tree reads and an independent git fetch checked
publication. Only the new local branch was aligned to the identical-tree API
commit. The 54 pre-existing remote heads (including main and earlier research
branches) match the before snapshot byte for byte. There are now 55 heads.
Receipts are evidence/stage1-publication.json and stage2-publication.json.
The initial evidence commit 64bb6748b6fefb78b86281513cb9b892a8bf5447 recorded
these receipts and 40 checksummed payloads. The later Chebyshev suggestion is
archived separately with its own clean entry, without rewriting those commits.

`evidence/final-acceptance.json` binds all six Lean/entry source files to their
accepted hashes. `evidence/lean-final-accepted.log` records Lean 4.24.0,
Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7, the complete dependency manifest,
all five zero-exit builds and 53 complete axiom outputs: 33 new, 20 inherited.
Only propext, Classical.choice and Quot.sound occur; no accepted sorryAx or
native evaluation axiom occurs. Failed development logs are labeled and kept.

Run from the repository root:

```bash
sha256sum -c research/resolvable_rank/SHA256SUMS
bash research/resolvable_rank/check.sh /path/to/pinned/mathlib4
python research/resolvable_rank/check_experiment.py
python research/resolvable_rank/check_approximation.py
python research/resolvable_rank/check_boundaries.py
```

The exact cloud environment exports and commands are in COMMANDS.md. The
checksum list excludes itself to avoid a self-reference; all other research
payload/evidence files are covered. Tests are complete; remaining limitations
are analytic/formalization/resource-model boundaries in FORMAL_COVERAGE.md,
not unresolved authentication or environment blockers.

## Subsequent Chebyshev suggestion

[6ede193fc373f0839786292278b1c05837683d30](https://github.com/20171806011/EM-FloatFormer/commit/6ede193fc373f0839786292278b1c05837683d30)
archives the independent true-root interpolation improvement. Its tested tree
is 4ccb7429c472086ced4aa2a4626a0db1d1122045; its parent is the initial evidence
commit 64bb6748b6fefb78b86281513cb9b892a8bf5447. The new receipt is
`evidence/chebyshev-publication.json`. No prior commit was rewritten.

`evidence/overall-acceptance.json` binds the eight Lean/entry sources to both
accepted runs. There are now 66 DISTINCT accepted axiom outputs: 46 new and 20
inherited. `lean-chebyshev-accepted.log` supplies the 13 new actual DCT/root and
energy proofs; the older 53-output log stays unchanged. Four seeded numerical
entry points pass, with the analytic/operational boundaries kept explicit.
The exact universal pool is deferred, not counted as a proven enhancement.

Additional reproduction:

```bash
bash research/resolvable_rank/check_chebyshev.sh /path/to/pinned/mathlib4
python research/resolvable_rank/check_chebyshev.py
```

The following final evidence-only commit records this receipt and the updated
checksum manifest. It changes no tested mathematical source. The final remote
ref, exact tree, source bytes, all payload checksums and 54 old remote heads are
independently checked again after its publication.
