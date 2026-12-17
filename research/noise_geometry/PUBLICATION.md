# Publication receipts

Repository: https://github.com/20171806011/EM-FloatFormer
Independent branch: research/phase2-noise-geometry
Independent worktree: /workspace/scratch/942faac06ec6/em-floatformer-noise-geometry

Fixed fetched baseline: 98c632edf5acfbc3aa2d26cfd4f6333ff34bbe9b
Baseline tree: dbb19036537ec17df8733d7acec6b16fba6cde70

First milestone, published before geometry continuation:
[775a1bad0e55849bb3e729f8924e6d50f6dd868b](https://github.com/20171806011/EM-FloatFormer/commit/775a1bad0e55849bb3e729f8924e6d50f6dd868b)
Tree 3b5db23b3a484682674025e479492b453c6643f0; parent is the fixed baseline.
All 17 changed file blobs and the tree/parent were matched through the GitHub
API; an independent git fetch matched the same tree.

Full geometry/locality content milestone:
[8e9f49031db24b4c5e651517990bc22566fc42c8](https://github.com/20171806011/EM-FloatFormer/commit/8e9f49031db24b4c5e651517990bc22566fc42c8)
Tree b1ae2b3f5e94b330b48bc1c8d10cbde8e65a5a13; parent is 775a1bad.
All 29 changed file blobs and the tree/parent were matched through the GitHub
API, then independently fetched. Accepted source byte hashes equal the Git
blob contents. The only worktree alignment was a guarded soft reset on the
NEW branch to the API-authored commit with exactly the same tested tree.

Before publication there were 53 remote heads. After the content commit there
were 54; every one of the original 53, including main and all prior research
branches, matched the initial snapshot. See evidence/remote-before.txt,
evidence/remote-content.txt and both publication JSON receipts. No force push,
old branch edit, merge, external message, or paper draft was made.

This metadata follow-up records receipts and SHA256 checksums; it also makes
one harmless decimal approximation in LOCALITY.md more precise. Mathematical
source and accepted tests are unchanged from the full content milestone.
The final metadata commit is verified again after publication; its SHA cannot
be embedded into itself and is reported in the conversation.

Local integrity command from repository root:

```bash
sha256sum -c research/noise_geometry/SHA256SUMS
```

Tool transport used the authorized GitHub create_tree/create_commit/update_ref
API, with exact expected parent and force=false; API tree SHAs had to equal
local tested tree SHAs before any ref update. No credential material was read.
