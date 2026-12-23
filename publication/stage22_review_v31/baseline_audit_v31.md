# Publication Consistency & Epistemic Verifier v3.1 Report

- **Schema Version:** `stage22_cross_paper_audit_v31`
- **Package ID:** `EMFF-S22-W09-VERIFIER-V31`
- **Verdict:** **`WAVE4_ARCHIVE_INTEGRITY_PASS_ONLY (7_PENDING)`**
- **`CAMERA_READY_PASS` Revoked:** `True`
- **Archive Integrity OK:** `True`
- **PENDING Claims:** `7`
- **Distinct Submission Blockers:** `7`
- **Submission Ready:** `False` (`--strict-submission` exit `2`)
- **Allowed Cloud-CI Verified Theorems:** `177`
- **Gate Status:** `D9=FAIL`, `D10=FAIL`, `D11=FAIL`, `D12=FAIL`

## Submission Blockers

| Blocker ID | Category | Hits | Summary |
| :--- | :--- | ---: | :--- |
| `V31-PENDING-CLAIMS` | `pending_revocation` | 7 | 7 PENDING claim(s) exist; CAMERA_READY_PASS revoked. |
| `V31-STALE-CAMERA-READY-BADGE` | `pending_revocation` | 5 | Stale CAMERA_READY_PASS badge remains in active docs/audit output while claims are PENDING. |
| `V31-LEAN-INFLATION` | `lean_theorem_inflation` | 14 | Unscoped Lean theorem/LOC/STATIC_ONLY inflation or premature 185-theorem claim (allowed Cloud-CI verified count=177). |
| `V31-D9-BANNED-OVERCLAIMS` | `D9` | 6 | Banned overclaim(s) or unclustered/query-level p-value(s) found in manuscript prose. |
| `V31-D10-INTERNAL-TOKEN-LEAKS` | `D10` | 164 | Internal codenames, service tags, CU balances, commit SHAs, host paths, emails, or usernames leaked. |
| `V31-D11-BIBLIOGRAPHY-FRESHNESS` | `D11` | 5 | Bibliography fails max_ext_ref_year >= 2022 or external ratio >= 65%. |
| `V31-D12-PORTFOLIO-OVERLAP-OR-RULEHOST` | `D12` | 4 | Portfolio overlap, prior Zenodo theorem overlap, Stage12 mixing, or missing Row-0 rule host. |

## D11 Bibliography Summary

| Manuscript | Role | Total | External | Ext. Lit. | Ext. Ratio | Max Ext. Year | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| `publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.tex` | `paper_a_formal` | 14 | 6 | 6 | 0.4286 | 2015 | `FAIL` |
| `publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.tex` | `paper_b_real_rf` | 10 | 9 | 6 | 0.9000 | 2011 | `FAIL` |
| `publication/stage22_omnibus/EM_FLOATFORMER_MAIN_PAPER_SKELETON.md` | `main_ml_paper` | 22 | 13 | 11 | 0.5909 | 2015 | `FAIL` |
