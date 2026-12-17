# Publication verification

Research commit:
https://github.com/20171806011/EM-FloatFormer/commit/913087250f7cc2f6d250d3692f65caba345d6110

Branch:`research/phase2-liouville-clusters`.
Parent:`71fca9910c2b3f2a334958a638591d076bc7ae4e`.
Tested/published tree:`d8dd4d3e782879e6a8cf351d84bf35740868eb0b`.
Local pre-publication commit:`c88fd82e77b7381ef797712d371d90f9fe7c3b40`.

Publication used the authorized GitHub Git-object connector: exact Git blob
bytes were uploaded on the fixed parent tree, the returned tree SHA was
compared to the tested local tree, then a commit and previously absent
independent branch were created. Commit metadata differs from the local
commit; the entire file tree is IDENTICAL.

Verified by the commit and branch-ref APIs: parent, tree and research SHA.
The commit-pinned PROOF.md and full lean-final.log were fetched through
their raw GitHub URLs. The remote log has all72 axiom outputs, no compiler
error and no sorryAx. `git fetch origin research/phase2-liouville-clusters`
returned the same commit, whose tree matched the tested local files.
Only then was the new local branch aligned with `git reset --soft`; the
working tree was clean before and after, and no file content was reset.

`git ls-remote --heads origin 'main' 'research/phase2-*'` was captured before
and after publication. All10 pre-existing selected heads, including main
and the previous transcendental-query branch, were unchanged. The only new
selected ref is this research branch. The snapshots are in evidence/.

The following metadata commit records this verification and updates
checksums. It is published by a non-force expected-SHA update of THIS branch.
The final report gives the final remote head after another verification.
No earlier research source or branch is overwritten.
