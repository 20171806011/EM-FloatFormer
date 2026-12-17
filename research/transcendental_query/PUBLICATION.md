# Publication and remote verification

Research checkpoint:
https://github.com/20171806011/EM-FloatFormer/commit/3c6881ad8a677adb22a6b4ca4e546d15bca9c41e

Independent branch: `research/phase2-transcendental-query`.
Parent: `c5c94e8264a34f6fa885c315123a34efd2ef3df3`.
Published/tested tree: `1fc8bcc1cb7b786119b8f887db763a062b123481`.

The local tested commit was808e185fb4b0e20d057d89799f756136dc7b119c.
Publication used the authorized GitHub Git-object connector: create tree,
compare its SHA to the local Git tree, create a commit with the fixed parent,
then create the previously absent independent branch. The remote commit has
different author/time metadata but the IDENTICAL file tree. No force update
of an existing research branch or main was performed.

Observed verification:

- GitHub's commit API returned the exact parent and tree above.
- The branch-ref API returned the published checkpoint SHA.
- The proof and full successful Lean log were fetched through their actual
  commit-pinned raw GitHub URLs. The remote log contains all80 axiom lists,
  no compiler error and no sorryAx.
- `git fetch origin research/phase2-transcendental-query` returned the same
  commit. Local and fetched tree hashes matched. Only then was this new
  local branch aligned with `git reset --soft` to the remote commit; both
  before and after, the working tree was clean. No file was reset or lost.
- `git ls-remote --heads origin 'main' 'research/phase2-*'` was captured in
  `evidence/remote-before.txt` and `evidence/remote-after-stage1.txt`.
  All9 pre-existing selected heads were unchanged. The sole new selected
  ref was this research branch at the published checkpoint.

The following metadata commit only records this verification and updated
artifact checksums. Its publication uses a non-force expected-SHA ref update
on THIS branch. The final response reports the final remote head after
checking it again. The research source and successful Lean log remain those
in the checkpoint linked above.
