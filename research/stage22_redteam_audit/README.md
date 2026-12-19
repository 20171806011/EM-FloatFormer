# Stage 22 v2 Adversarial Red-Team Audit (`research/stage22_redteam_audit`)

Deterministic pure-stdlib static, AST, prose, CRLF-brittleness, and cross-package semantic red-team audit simulating a combined NeurIPS/ICML Senior Area Chair + Astra 6.3 Persistent pre-flight review across all 15 Stage 22 v2 packages.

## Contents

- `__init__.py` — Package exports (`AUDIT_SCHEMA_ID`, `TARGET_PACKAGES`, `Finding`, scanner entrypoints).
- `redteam_scanner.py` — Pure-stdlib scanner covering Dot #59 defect classes (`RT01`–`RT08`) plus cross-package semantic checks (`RT09`–`RT15`). Strictly read-only on audited targets; zero GPU, network, Lean, or blind-split access.
- `redteam_findings.json` — Deterministic, pure-LF, strictly finite JSON findings report emitted against the live repository (`103` package files + `72` test files -> `101` findings: `P0=9, P1=20, P2=72`).
- `REDTEAM_AUDIT_REPORT.md` — Ranked P0 / P1 / P2 audit report with exact paths, line numbers, concrete 1-line fixes, full `research/stage22_*/tests/` CRLF brittleness inventory, and Lean/prose reconciliation notes.
- `tests/test_redteam_audit.py` — 12 unit & integrity tests verifying planted synthetic bugs fire, benign code stays clean, `redteam_findings.json` is valid/finite/LF, and `scan_file_hygiene` + `SHA256SUMS` pass cleanly.
- `SHA256SUMS` — Pure-LF, POSIX-sorted SHA-256 manifest covering every file in this directory except `SHA256SUMS`.

## Usage

Run scanner (read-only against repository):

```sh
python -B research/stage22_redteam_audit/redteam_scanner.py --out research/stage22_redteam_audit/redteam_findings.json
```

Run unit & hygiene tests:

```sh
python -B -m unittest research.stage22_redteam_audit.tests.test_redteam_audit -v
```
