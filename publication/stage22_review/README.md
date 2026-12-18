# Stage 22 Wave-2 Fleet-R: Harsh Independent Referee Audit & Cross-Paper Consistency Engine

**Package Identifier:** `EMFF-S22-FLEET-R-REVIEW-V1`  
**Base Commit:** `bfcb035b` (branch `stage22/review`, auditing Wave-1 Route 2 publication suite anchored at `dad4d52c`)  
**Execution Policy:** Strictly static read-only inspection across the repository (zero local `lean`/`lake`/`elan`, zero GPU, zero external escrow reads; write scope confined strictly to `publication/stage22_review/`).

## Package Inventory

| File | Role |
| :--- | :--- |
| [`check_cross_paper_consistency.py`](check_cross_paper_consistency.py) | Deterministic cross-paper numerical, Lean provenance, overclaim/downgrade (`D1`–`D8`), `PENDING`-slot, LaTeX citation/label/figure, and Markdown-link consistency engine. |
| [`cross_paper_audit.json`](cross_paper_audit.json) | Machine-readable, strictly finite canonical audit ledger (`17` severity-ranked findings: `3 CRITICAL`, `9 MAJOR`, `5 MINOR`). |
| [`REFEREE_AUDIT_REPORT.md`](REFEREE_AUDIT_REPORT.md) | Line-by-line *Nature* / *ICML* / *IEEE Trans. IT* Reviewer #2 audit report with exact file paths, line numbers, forensic root-cause proofs, and copy-pasteable minimal fixes. |
| [`tests/test_cross_paper_review.py`](tests/test_cross_paper_review.py) | Standalone verification suite checking deterministic regeneration, static zero-Lean isolation, exact detection of all cross-paper invariants and defects, repository hygiene, and `SHA256SUMS`. |
| [`SHA256SUMS`](SHA256SUMS) | Exact SHA-256 manifest covering every file in `publication/stage22_review/` (excluding `SHA256SUMS`). |

## Reproduction & Verification

Run from the repository root with bytecode generation disabled (`-B`):

```bash
python -B publication/stage22_review/check_cross_paper_consistency.py --check
python -B -m unittest -v publication.stage22_review.tests.test_cross_paper_review
python -B scripts/ci/verify_manifests_and_hygiene.py
```
