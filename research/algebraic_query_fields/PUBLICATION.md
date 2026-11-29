# Published research checkpoint and remote verification

Baseline: [2851c353784853215a826609f4ba44516aa5a640](https://github.com/20171806011/EM-FloatFormer/commit/2851c353784853215a826609f4ba44516aa5a640).
Published mathematical/source/evidence checkpoint:
[9ab08030b504258f7f7ba011bc0f73efaaecde9b](https://github.com/20171806011/EM-FloatFormer/commit/9ab08030b504258f7f7ba011bc0f73efaaecde9b).
Independent branch: `research/phase2-algebraic-query-fields`.
Tree: `b38b486ca0e7152fad9007c44e8c617f7a0302cc`.
The checkpoint contains23 new files; no file outside the new directory changed.
This later metadata commit records the already verified publication.

Publication used the authorized GitHub connector Git-object calls:

1. `create_tree` on repository `20171806011/EM-FloatFormer`, base tree
   `c0e35e9c95d07ab2103360730ada1c16d638b2dd`, all23 UTF-8 file entries with
   their actual Git modes. Returned tree exactly matched the local tree.
2. `create_commit` with that tree and the sole parent2851c353..., returning
   `9ab08030b504258f7f7ba011bc0f73efaaecde9b`.
3. `create_branch` for the previously absent new branch, at that commit.

The GET commit response confirmed its sole parent and exact tree. Raw README
and AXIOMS.txt retrieved at the immutable commit matched local strings
exactly. Git transport then independently confirmed the branch head:

```bash
git ls-remote --heads origin 'refs/heads/main' 'refs/heads/research/phase2-*'
git fetch origin research/phase2-algebraic-query-fields
```

The local new branch was aligned with that connector-created commit only
after checking a clean worktree and identical tree hashes. Previous branches
and main were not reset or updated. The protected-ref snapshot is recorded
in evidence/remote-verification.json; every listed value was unchanged in
the pre/post publication reads. There were no denied or pending writes.

Final build source hashes and full dependency/axiom evidence were already
published in the checkpoint. This metadata addition does not alter checked
Lean or Python source. The next continuation should use this branch's
verified final head and follow NEXT_TASK.md; the substantive checkpoint is
independently addressable by the immutable link above.
