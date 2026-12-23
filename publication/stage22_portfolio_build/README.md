# Zero-Overlap 4-Manuscript Portfolio Build & Cross-Submission Audit Harness (`publication/stage22_portfolio_build/`)

Read-only LaTeX compilation and cross-submission audit harness for the Stage 22 four-manuscript portfolio (`paper_a_formal`, `companion_frozen_note`, `paper_b_real_rf`, `main_ml_paper`) plus existing `publication/stage22_paper_*` directories, directly reusing policy rules and `run_audit_v31` from `publication/stage22_review_v31/check_cross_paper_consistency_v31.py`.

**Guardrails:** Never modifies manuscript or historical repository directories; compiles inside an isolated temporary directory (zero `.aux`/`.log`/`.bbl`/`.pdf` artifacts left in-tree); never invokes `lean`/`lake`/`elan`, GPU, Colab, network package installers (`-disable-installer -disable-write18` on MiKTeX, `-no-shell-escape` on TeX Live), or `blind64`; sanitizes host paths, usernames, and emails out of all report excerpts.

## Files

- `__init__.py` — Package metadata, preferred role directory order (`stage22_paper_a_v2`, `stage22_paper_b_v2`, `stage22_companion_note`, `stage22_main_ml_v2`, with fallbacks to existing `stage22_paper_*` and `stage22_omnibus/EM_FLOATFORMER_MAIN_PAPER_SKELETON.md`), and prior 5-Zenodo preprint catalog.
- `audit_and_build_portfolio.py` — Main harness checking:
  - **(a) LaTeX & BibTeX integrity:** balanced `\begin`/`\end` environments and braces, document structure, safe `\input`/`\include` expansion, missing figures (`\graphicspath`-aware), duplicate labels, undefined `\ref`/`\eqref`/`\autoref`/`\cref`/`\hyperref`, unused labels, inline `\bibitem` and external `.bib` parsing (`@string`, duplicates, malformed entries, missing `.bib` files), undefined/unused `\cite*` keys, and v3.1 bibliography freshness (`max_ext_ref_year >= 2022`) + external citation ratio (`>= 65%`).
  - **(b) Pairwise zero-overlap:** compares every pair of selected portfolio manuscripts for shared theorem IDs, table IDs/content fingerprints (normalized 3-row and full-body SHA-256), and figure stems/SHA-256 digests; checks `Stage12Math.C1..C5` decoupling from Paper A, `solve_sealed_table_rule_host` Row-0 presence in Main ML empirical tables, and overlap against all 5 prior Zenodo preprints (`01-online-memory` through `05-safe-revision`).
  - **(c) Internal codenames & hygiene:** scans every expanded `.tex`, `.bib`, and `.md` file using v3.1 `D10_TOKEN_RULES` (`Fleet-*`, `Dot2API`/internal review tags, `colab`, CU balances/units, raw commit SHAs, host paths, emails, local OS username) with redacted excerpts.
  - **(d) Isolated 2-pass `pdflatex` + `bibtex` build:** executes `pdflatex` pass 1, `bibtex` (when external `\bibliography` is present and `bibtex` is on `PATH`), and `pdflatex` pass 2 (plus optional pass 3 if rerun requested), capturing errors, warnings, undefined refs/cites, and overfull/underfull hboxes/vboxes into `portfolio_build_report.json` — or runs a clean syntax-only audit when `pdflatex` is absent or `--skip-compile` is passed.
  - **v3.1 integration:** invokes `run_audit_v31` directly when `research/stage22_evidence/` core files exist.
- `portfolio_build_report.json` / `portfolio_build_report.md` — Deterministic baseline report generated against the current repository state (volatile compile timings and PDF byte sizes are excluded by `--check`).
- `d12_corpus_policy.json` — Machine-readable D12 3-way cryptographic corpus partition (`ORACLE TX 1-8` Main ML; `ORACLE TX 9-16`, `CTTC`, `Pluto`, `POWDER-RENEW`, `WiSig Days 1-3 + odd RX`, `LoRa`, `RadioML`, `LV5-ANG-v1.1` Paper B; `WiSig Day 4 + even RX` Stage-24 Paper C), global `.tex`/`.bib` ban on raw 7-char ORACLE USRP serials `(?i)\b312[34][0-9a-f]{3}\b` and raw GitHub Actions Run-ID URLs, `can_cannot_rules`, `PAPER_B_SOFT_MRC_QUARANTINE`, and allowlisted mathematical constants.
- `d12_firewall.py` — 3-layer zero-overlap, corpus-partition, and `.tex`/`.bib` D10 hygiene firewall (Layer 1: expanded theorem IDs, table numeric-tuple SHA-256, figure stems/SHAs, 8-word prose shingles, 5 prior Zenodo preprints; Layer 2: `d12_corpus_policy.json` enforcement + `assert_receipt_respects_can_cannot` + Soft-MRC quarantine; Layer 3: empirical high-precision metric cross-role leak check + `.bib` D10 scrub).
- `build_and_audit_v2.py` — **Strictly fail-closed** v2 portfolio builder and auditor targeting the 4 canonical `v2` manuscripts directly (retiring legacy V1 fallbacks), propagating ALL syntax, `.bib`, D12 firewall, `v3.2`, static Lean axiom/`bv_decide`, and compile blockers to exit code `2`. Supports `--mode day0` (`paper_a_formal` + `companion_frozen_note`) and `--mode full` (all 4 `v2` manuscripts).
- `tests/test_portfolio_v2_firewall.py` — Unit tests proving D12 corpus/serial/Run-ID rejection across `.tex` and `.bib`, D9 negation awareness, fail-closed `rc == 2` on any injected blocker, and clean live Day-0 pass.
- `tests/test_portfolio_build.py` — Legacy v1 harness unit and integration test suite.
- `SHA256SUMS` — POSIX-sorted pure-LF SHA-256 manifest covering all files in this directory (excluding `SHA256SUMS`).

## Usage

```bash
# Full audit + isolated 2-pass pdflatex/bibtex compile (if on PATH)
python -B publication/stage22_portfolio_build/audit_and_build_portfolio.py \
  --md-out publication/stage22_portfolio_build/portfolio_build_report.md \
  --write-sha256sums

# Syntax-only audit (skip LaTeX compilation)
python -B publication/stage22_portfolio_build/audit_and_build_portfolio.py --skip-compile --strict

# Deterministically verify saved report (ignoring compile duration / PDF timestamp bytes)
python -B publication/stage22_portfolio_build/audit_and_build_portfolio.py --check

# Fail-closed Day-0 early-ship audit + isolated pdflatex/bibtex compile (Paper A v2 + Companion Note)
python -B publication/stage22_portfolio_build/build_and_audit_v2.py --mode day0 --compile

# Fail-closed full 4-paper v2 portfolio & D12 firewall audit
python -B publication/stage22_portfolio_build/build_and_audit_v2.py --mode full --skip-compile

# Run unit tests (v1 + v2 firewall)
python -B -m unittest -v publication.stage22_portfolio_build.tests.test_portfolio_build publication.stage22_portfolio_build.tests.test_portfolio_v2_firewall
```
