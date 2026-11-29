# Published result and frozen scope

The complete tested result is commit
[`c693c2b9cc96b6f5c3cd02c3c6748c4e81ec2942`](https://github.com/20171806011/EM-FloatFormer/commit/c693c2b9cc96b6f5c3cd02c3c6748c4e81ec2942),
parent `4cb53b06884b4f37e94c91902df390a8c65ffbca`.
Its tree is `c3f45cc8a76ce06be2402ada7f2fc75e3424bb48`, exactly equal to the
locally tested tree. GitHub API readback matched README, the full accepted Lean
log and acceptance JSON byte for byte. Independent `git fetch` verified the
published commit and tree. This evidence-only follow-up changes no theorem,
Lean source, experiment, or accepted test result.

The only ref written by this round is
`research/phase2-evidence-address`. main is unchanged. Of the 56 pre-existing
heads, 55 remained byte-identical during the primary verification. The other
head, `research/stage7-feedback-weighting-lean4`, advanced from
`2035ea3268f61313e22c001d4be7dbe8e660afb0` to
`03e3b68ecb278c2a1860c0b345ea0d4868974537` during concurrent work. This round
never wrote that ref; its movement is recorded, not reverted. The two snapshots
and exact comparison are in `evidence/remote-before.txt`,
`evidence/remote-after-primary.txt`, and `evidence/publication.json`.

The final branch head is independently fetched and checked after publishing
this evidence-only commit. Its immutable link is included in the delivery reply.
The original main and prior research branches are never pushed or force-updated.

This is the single newly authorized round. It is frozen at delivery. No
NEXT_TASK, new research question, scheduled continuation, or further round is
created. Remaining formalization boundaries are scope disclosures in
FORMAL_COVERAGE.md, not pending autonomous tasks.
