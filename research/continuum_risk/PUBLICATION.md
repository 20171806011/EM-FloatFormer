# Published continuous-query risk checkpoint

Repository: https://github.com/20171806011/EM-FloatFormer
Independent branch: `research/phase2-continuum-risk`.

- Fixed baseline: `acf03eacdabb4c5337b425031281f5820259e715`
- Baseline tree: `cb901df12ce0448eb03c22ba65903dab57e9e075`
- Research commit: [`daf844877a5480ac1910f82115e6556f8cbe342f`](https://github.com/20171806011/EM-FloatFormer/commit/daf844877a5480ac1910f82115e6556f8cbe342f)
- Research tree: `2b3476e5ea18956b9aaeb44a5cee51da1d9284d9`

The remote commit has exactly the fixed baseline as its parent and exactly
the locally tested tree. GitHub's commit and ref APIs were read back; raw
PROOF.md and the full successful Lean log were fetched and compared byte
for byte to the committed local blobs. The remote log contains all50 axiom
outputs and no error or sorryAx. `git fetch` independently retrieved the
same commit, parent and tree. Only then was this NEW local branch aligned
to the remote metadata with `git reset --soft` (no file change).

`evidence/remote-before.txt` and `remote-after-stage1.txt` show that main and
all10 previous phase2 research heads remained unchanged. Details are in
`evidence/publication-stage1.json`. All24 tested working files were also
checked byte-for-byte against their fetched Git blobs. The only follow-up
commit adds this publication record, the remote-verification evidence and
SHA256SUMS. It uses an expected-head lease with force=false.

Actual isolation/publication checks included:

```bash
git fetch origin research/phase2-liouville-clusters
git rev-parse FETCH_HEAD
git worktree add -b research/phase2-continuum-risk \
  /workspace/scratch/942faac06ec6/em-floatformer-continuum-risk \
  acf03eacdabb4c5337b425031281f5820259e715
git ls-remote --heads origin 'main' 'research/phase2-*'
git fetch origin research/phase2-continuum-risk
git rev-parse FETCH_HEAD
git rev-parse FETCH_HEAD^{tree}
git rev-parse FETCH_HEAD^
```

The configured fetch only writes FETCH_HEAD for these ad-hoc branch pulls;
we corrected the initial attempt to read an absent origin tracking ref.
No permission denial or unsolved environment blocker remained. Write
transport was the authorized GitHub Git-object tools, with the complete
new-file blobs and executable mode, and a tree-SHA equality check BEFORE
creating the remote commit and previously absent branch.

See[VERIFICATION](VERIFICATION.md) for exact Lean and codec commands,
versions, results and unformalized operational steps. The mathematical
checkpoint narrows mechanisms, not the unrestricted[7/8,1] interval.

## Dense/sparse follow-up

The parent sent the actual-cell dense/sparse candidate while the first
checkpoint was finishing. It is independently audited inDENSE_SPARSE.md,
with24 additional checked declarations and the continuous-cell regression.
The latest successful build is`evidence/lean-grid-final.log`(74 axiom
outputs), not the historical50-output first log. The verified follow-up research commit is
[`5dd7dca1532e12ebe740ba6a6182528a0c0a7cf2`](https://github.com/20171806011/EM-FloatFormer/commit/5dd7dca1532e12ebe740ba6a6182528a0c0a7cf2),
tree`11a1a1257a3d1758132158fdb2d6752190f8a497`, with exactlyda89a37c as its
parent. It continues only this own new branch. The remote commit/ref APIs,
raw DENSE_SPARSE.md and full74-output Lean log were read back and matched;
Git fetch then independently verified parent/tree and all38 artifact
checksums and bytes. All11 original protected heads remain unchanged.
`evidence/publication-grid.json` and`remote-after-grid.txt` preserve those
checks. The final metadata commit only adds this record, those snapshots
and the updated checksum list, under an expected-head lease andforce=false.
