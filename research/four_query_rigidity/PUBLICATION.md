# Isolated publication receipts

The input commit is 5396999567076eea25ea9a7e5d99c20fbb5f5cf9, tree
9d6a0f37e4fc44664c6c89d4411178b8e9494064. Worktree:
/workspace/scratch/942faac06ec6/em-floatformer-four-query.
Only branch research/phase2-four-query-rigidity is written.

The first completed milestone was committed and remotely published before
the repair stage:

* Commit 3d775e7de571a5d8022b62928a6dbf08b4e2edac
* Parent 5396999567076eea25ea9a7e5d99c20fbb5f5cf9
* Tree 31e1ee8dcdf4fe40a791c08af2ee22d024058b36

An explicit fetch verified the remote head, parent, full tree equality,
and clean isolated worktree before aligning its own branch. The second
checkpoint uses the same Git-object transport, verifies exact tree equality,
and updates only this new ref with expected_sha=3d775e7de571a5d8022b62928a6dbf08b4e2edac
and force=false. Its final commit URL is reported after remote verification;
the commit containing this record supplies its immutable ID.

Protected heads to recheck without writes:

* main: a16f6e6ee58db81d6ed9eefe3a81b1fb295f9cd9
* research/phase2-noisy-index: 97017ee62ab93e4910fa0b2fc934fc60224d752f
* research/phase2-a2-curvature-gaussian: 351a81fa0d52368e49cdbe429cf47b0cb2b4d0f4
* research/phase2-cache-observation-computation: c1cac030e44977b923accfd86cb7fd83c2b573c2
* research/phase2-one-read-continuum: 5396999567076eea25ea9a7e5d99c20fbb5f5cf9
