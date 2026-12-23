# Publication Consistency & Epistemic Verifier v3.1 (`publication/stage22_review_v31/`)

Fail-closed cross-paper verification engine and zero-overlap 4-manuscript portfolio scaffold replacing the frozen `publication/stage22_review/` Wave-4 rubber-stamp verifier. Strictly read-only across the rest of the repository; **never** runs `lean`/`lake`/`elan`, GPU, Colab, or network APIs.

## Files

- `__init__.py` — Package constants, `CIStatus` enum, and threshold configuration.
- `check_cross_paper_consistency_v31.py` — Strict fail-closed v3.1 verifier enforcing:
  - **(a) Pending-claim revocation:** Revokes `CAMERA_READY_PASS` whenever any `PENDING` claim exists in `evidence.jsonl` or `CLAIM_LEDGER.md`, emits `WAVE4_ARCHIVE_INTEGRITY_PASS_ONLY (<N>_PENDING)`, flags stale `CAMERA_READY_PASS` badges, and exits non-zero (`2`) under `--strict-submission`.
  - **(b) Lean theorem inflation blocker & `ci_status` enum lock:** Blocks unscoped `519` / `29,991` / `342 STATIC_ONLY` claims in submission titles, abstracts, and prose; locks headline verified theorem count to `177`, bumping to `185` **only** when a valid green GitHub Actions Cloud-CI URL is registered via `--ci-registry` (or `FORMAL_THEOREM_MAP.json`).
  - **(c) `D9` Banned overclaims:** Flags `3.712x` attention speedup, `Stage-1 Proto-Grokking`, `7x PHASE`, bare `16.3x`, and aggregate/query-level p-values lacking root clustering.
  - **(c) `D10` Internal-token scrubber:** Flags `Fleet-*`, `Dot2API` / internal review tags, `colab`, `CU` balances/units, raw commit SHAs, host paths, emails, and local OS usernames in manuscript `.tex` (and manuscript `.md`) files.
  - **(c) `D11` Bibliography freshness:** Requires `max_ext_ref_year >= 2022` and `>= 65%` external citations per submission manuscript (tracking self-preprints separately so they cannot mask stale external bibliographies).
  - **(c) `D12` Portfolio zero-overlap & Row-0 `RuleHost`:** Checks 4-manuscript portfolio (`paper_a_formal`, `companion_frozen_note`, `paper_b_real_rf`, `main_ml_paper`) + 5 prior Zenodo preprints for shared main theorem IDs, figures, primary tables, `Stage12Math.C1..C5` mixing into Paper A, and mandatory Row-0 `solve_sealed_table_rule_host` in Main ML empirical tables.
- `check_cross_paper_consistency_v32.py` — Upgraded fail-closed v3.2 verifier targeting the 4 canonical `v2` manuscripts directly (retiring legacy V1 fallbacks), reading dynamic formal counts (`193` approved E1 baseline + `8` P04 = `201`) from `research/stage22_formal_sync/FORMAL_THEOREM_MAP_V3.json`, invoking pure-Python static Lean axiom & `bv_decide`/`ofReduceBool` auditing, auditing both `.tex` and `.bib` files, enforcing negation-aware D9 overclaim checking, integrating the 3-layer D12 firewall, and supporting `--roles` scoping for Day-0 formal verification (`paper_a_formal,companion_frozen_note`).
- `ARTIFACT_PROVENANCE_TEMPLATE.md` — Out-of-band provenance supplement template.
- `PORTFOLIO_ZERO_OVERLAP_MATRIX.md` — Exclusive scope matrix across the 4 manuscripts and 5 prior Zenodo preprints.
- `baseline_audit_v31.json` / `baseline_audit_v31.md` — Live strict baseline audit output against the current unpatched repository state.
- `tests/test_verifier_v31.py` — Unit tests verifying baseline blocker detection (`>= 6`), clean synthetic pass, CI-enum `177 -> 185` gating, and every individual `D9–D12` violation.
- `SHA256SUMS` — POSIX-sorted pure-LF SHA-256 manifest covering every file in this directory (excluding `SHA256SUMS` itself).

## Usage

```bash
# Strict submission audit (exits 2 on unpatched baseline; 0 only when fully ready)
python -B publication/stage22_review_v31/check_cross_paper_consistency_v31.py --strict-submission

# Deterministically regenerate and verify baseline_audit_v31.json (+ optional .md)
python -B publication/stage22_review_v31/check_cross_paper_consistency_v31.py --write-sha256sums
python -B publication/stage22_review_v31/check_cross_paper_consistency_v31.py --check

# Run optional audit with a registered green Cloud-CI URL for Stage22_CFO_Unwrap.lean
python -B publication/stage22_review_v31/check_cross_paper_consistency_v31.py \
  --ci-registry path/to/ci_status_registry.json --strict-submission

# Run v3.2 Day-0 formal-only strict check (exits 0 when clean, 2 on any blocker)
python -B publication/stage22_review_v31/check_cross_paper_consistency_v32.py --roles paper_a_formal,companion_frozen_note

# Run unit tests
python -B -m unittest -v publication.stage22_review_v31.tests.test_verifier_v31
```
