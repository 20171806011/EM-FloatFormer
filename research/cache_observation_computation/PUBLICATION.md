# Publication and isolation receipts

The user-selected parent is the remote commit
`351a81fa0d52368e49cdbe429cf47b0cb2b4d0f4`, tree
`96eadf89df7e3242d37e723a721e53ab34a3dcac`.
An independent worktree was created at
`/workspace/scratch/942faac06ec6/em-floatformer-coc` on new branch
`research/phase2-cache-observation-computation`. All new changes stay in
`research/cache_observation_computation`; the inherited audit is unchanged.

## First staged publication

Local commit `496cf69` was transported through the connected GitHub Git
object API, because the environment lacks a Git CLI push credential.
The created remote tree was checked equal to the local tree:
`37443df8da8223a5846b42c423b32619244e8e45`.
The API commit is
[`65ef48a38abdbcfe70727b3e72a4e4adfc3db7b1`](https://github.com/20171806011/EM-FloatFormer/commit/65ef48a38abdbcfe70727b3e72a4e4adfc3db7b1),
with parent exactly `351a81f...`. Creating the new branch succeeded.

The actual verification commands were:

```bash
git ls-remote origin refs/heads/main \
  refs/heads/research/phase2-noisy-index \
  refs/heads/research/phase2-a2-curvature-gaussian \
  refs/heads/research/phase2-cache-observation-computation
git fetch origin \
  refs/heads/research/phase2-cache-observation-computation:refs/remotes/origin/research/phase2-cache-observation-computation
git rev-parse HEAD^{tree} origin/research/phase2-cache-observation-computation^{tree}
```

Both trees printed `37443d...`; protected heads remained:

| Ref | SHA |
|---|---|
| main | a16f6e6ee58db81d6ed9eefe3a81b1fb295f9cd9 |
| research/phase2-noisy-index | 97017ee62ab93e4910fa0b2fc934fc60224d752f |
| research/phase2-a2-curvature-gaussian | 351a81fa0d52368e49cdbe429cf47b0cb2b4d0f4 |

After verifying identical trees, only the new local research branch was
aligned with `git reset --soft origin/research/phase2-cache-observation-computation`.
No other worktree or branch was reset. The repository ignores `.log`, so
complete Lean evidence logs were explicitly added with `git add -f`.

## Subsequent checkpoint

The next API commit uses the first remote stage as parent and updates only
the new branch, with `expected_sha=65ef48a38abdbcfe70727b3e72a4e4adfc3db7b1`
and `force=false`. Tree equality and remote heads are verified again.
The final response carries that resulting commit URL; a commit cannot
contain its own final SHA. These records distinguish local commit metadata
from the API-created commit while checking that their delivered file trees
are identical.
