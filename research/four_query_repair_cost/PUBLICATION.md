# Publication receipts and isolation

Fixed input: 3637bf1bb6d3f6bf412e171023f99cbec2c6d4ff, tree
69df91c780d05a468f7a8d967b1b399744dcd5de. Separate worktree:
/workspace/scratch/942faac06ec6/em-floatformer-repair-cost.
Only research/phase2-four-query-repair-cost is written.

The first milestone was published before the core-retention extension:

* Commit ad685f4ee280428c5d6fe52356644c8ff42a1b19
* Parent 3637bf1bb6d3f6bf412e171023f99cbec2c6d4ff
* Tree 38a69b01b037f53242651dc28185dd8c2bdd7759

An explicit fetch verified the remote commit, parent, full tree equality
and clean worktree. The second checkpoint uses an expected-SHA lease from
that first commit and force=false. Git-object transport checks local/remote
tree equality before committing; the final handoff reports the remote URL
after verification. The commit containing this file provides its own ID.

Protected heads (read-only verification):

* main a16f6e6ee58db81d6ed9eefe3a81b1fb295f9cd9
* research/phase2-noisy-index 97017ee62ab93e4910fa0b2fc934fc60224d752f
* research/phase2-a2-curvature-gaussian 351a81fa0d52368e49cdbe429cf47b0cb2b4d0f4
* research/phase2-cache-observation-computation c1cac030e44977b923accfd86cb7fd83c2b573c2
* research/phase2-one-read-continuum 5396999567076eea25ea9a7e5d99c20fbb5f5cf9
* research/phase2-four-query-rigidity 3637bf1bb6d3f6bf412e171023f99cbec2c6d4ff
