# Publication receipts and branch isolation

The fixed input is c1cac030e44977b923accfd86cb7fd83c2b573c2, tree
23e2ab13da4f7158beb9ca22c901349872f28804, from the prior independent
research branch. This continuation uses a separate worktree and only
`research/phase2-one-read-continuum`.

## First checkpoint, already remotely verified

Commit: e4e057ad4c6039553322b74312703419ccdb8542.
Parent: c1cac030e44977b923accfd86cb7fd83c2b573c2.
Tree: 245f76ee894e77c22f5708625139837bfa9cf5de.

This checkpoint contains the independently reviewed rational-grid and
affine-reader candidates, 15 new compiled declarations, numerical grid
checks and the complete successful/failed build records. It was published
before developing the bounded-formula and three-real-query results.
Git ls-remote and an explicit fetch verified its head; its remote tree
matched the local committed tree. Only the new worktree's own branch was
aligned to the API-created commit after that comparison.

## Second checkpoint transport

All subsequent code, proofs and logs are committed locally first. Since
Git CLI write credentials are absent, authorized GitHub Git-object tools
create exactly that tree, with a mandatory local/remote tree-SHA equality
check before creating the commit. Update only this branch with
expected_sha=e4e057ad4c6039553322b74312703419ccdb8542 and force=false.
After the update, verify the remote head and parent, fetch this branch,
and compare full trees. The resulting commit URL is reported in the final
handoff; the commit containing this file supplies its own immutable ID.

Protected heads at the fixed start (read-only checks):

* main: a16f6e6ee58db81d6ed9eefe3a81b1fb295f9cd9
* research/phase2-noisy-index: 97017ee62ab93e4910fa0b2fc934fc60224d752f
* research/phase2-a2-curvature-gaussian: 351a81fa0d52368e49cdbe429cf47b0cb2b4d0f4
* research/phase2-cache-observation-computation: c1cac030e44977b923accfd86cb7fd83c2b573c2

No command in this continuation writes any of those refs. The final
handoff includes their remote recheck. API-created commit metadata can
differ from the preliminary local commit, but tree contents must match.
