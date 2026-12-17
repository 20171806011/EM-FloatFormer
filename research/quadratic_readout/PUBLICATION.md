# Publication and branch isolation

Repository: https://github.com/20171806011/EM-FloatFormer

Fixed baseline: fa76ca6b2f8dceac4d497c18bcf35fd5ef7f9e22
(tree 1b477e42b1d18c4a85d1985149aacc27c8bee1a4).
Independent worktree: /workspace/scratch/942faac06ec6/em-floatformer-quadratic.
New branch: research/phase2-quadratic-readout.

The quadratic milestone was published and verified BEFORE the degree
follow-up. Immutable stage commits:

1. [Quadratic theorem](https://github.com/20171806011/EM-FloatFormer/commit/be17be51b1f21782fbb939d94caac947f28a0bf3)
   parent fa76ca6b2f8dceac4d497c18bcf35fd5ef7f9e22;
   tree 8c1a2ecdd1d670b2b1d8871cbb704d1ae7864a1a.
2. [Fixed-degree cost](https://github.com/20171806011/EM-FloatFormer/commit/a1ef68a754cc5c2fbcf36696a7ce01b6c096cb3e)
   parent be17be51b1f21782fbb939d94caac947f28a0bf3;
   tree 62317919a2aa7db3c7934c381231e397ca8f9e46.

Both API commit objects and CLI fetches were checked against their exact
parents and the locally tested Git trees. GitHub raw URLs for the actual
capacity source, fixed-degree proof and all 63 final axiom outputs were
retrieved successfully. Remote creation used the absent independent branch;
its subsequent update used an expected-head lease and force=false. No main
or earlier research ref was updated. Local-only commits were aligned to
the verified remote identities with `git reset --soft FETCH_HEAD` only after
equality of tested trees was checked; no source rollback/reset was used.

The 13 protected refs in evidence/protected-before.txt and protected-after.txt
were compared to `git ls-remote --heads origin` after publication and were
identical, including main and the prior sensor-bin branch. New content lies
only under research/quadratic_readout. There are no paper edits or claimed
new neural recordings. The follow-up metadata commit records these receipts
and the SHA256SUMS manifest; it changes no Lean theorem or experiment.

Actual source entry points, exact Lean/dependency revisions, failed attempts,
success logs, diagnostic counts and formal/written boundaries are in
VERIFICATION.md. NEXT_TASK.md supplies the next falsifiable test and stopping
condition. The unrestricted continuous-query exponent remains unresolved.
