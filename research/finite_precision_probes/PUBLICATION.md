# Publication and integrity receipt

Repository: https://github.com/20171806011/EM-FloatFormer
Branch: research/phase2-finite-precision-probes
Fixed baseline: 802b9ea3e34f0f433cbeb0c99989f2fe8b7cd996

The representation stage was published first at
9def08f2d98f300b03bb2409f65a792165cfd12e
(tree 755ad8f68809a4c1478ee80d643fc002dff1eadb, parent the fixed baseline).
The separate probe stage and final build were published next at
80c8c37f4941be17b3ac1ad6023ac179f66bd7e6
(tree 631116ec825183b8a7e33efbe8aae182c4087c97, parent the first stage).
Both remote trees, parents and every changed blob were verified through
the GitHub API and fetched through git. The current receipt-only commit
follows that second stage; it changes no proof or executable.

All 51 pre-existing remote heads, including main and the previous research
branches, are unchanged. The only added head is this independent branch.
refs-before.txt and refs-stage1/stage2-verified.txt record those comparisons.
publication.json records both published commit/file identities. All changes
since the fixed baseline are inside research/finite_precision_probes.

From the repository root, verify the complete delivered file set with:

    sha256sum -c research/finite_precision_probes/SHA256SUMS

The manifest covers every tracked file in this research directory except
itself, including exact raw logs and rejected development attempts. Source
and generated olean hashes for the accepted final build are separately
recorded in evidence/final-build.json. The historical representation-build
receipt belongs to the first published stage; the later Python refinement
adds per-operation register checks without changing risk or coefficients.

The actual commands and scientific evidence boundaries are in
VERIFICATION.md and FORMAL_COVERAGE.md. This receipt is not an additional
claim of end-to-end formalization or outward-certified numerical compilation.
