# Paper A v2: Formal Verification, Gauge-Identifiability, and Exact Statistical Gate Certification

Self-contained Day-0 LaTeX manuscript and automated hygiene/citation checker targeting **ITP / CPP / IEEE TIT**.

## Package Contents

- `main.tex` — Publication-grade double-blind Day-0 manuscript (`\anonymizetrue` default) with three embedded vector TikZ figures (`fig:identifiability`, `fig:cfo-unwrap`, `fig:em2-gates`), Section 3.4 *Verified Evaluation Certification* (`P04-1`--`P04-4`), and Appendix B *CI Provenance and Supplemental Optimizer/Gate Micro-Lemmas* (`P04-5`--`P04-8`).
- `refs.bib` — Curated bibliography of 56 verified references (48 external, 85.7% external; 24 external works from 2022--2025; zero raw GitHub Actions Run/Job IDs or internal codenames).
- `ARTIFACT_PROVENANCE.md` — Segregated provenance supplement archiving raw GitHub Actions Cloud CI run/job IDs, commit anchors, pinned `mathlib4` revision, certificate references, and LF SHA-256 digests out of the double-blind manuscript body.
- `check_paper_a_v2.py` — Pure-stdlib Python verifier checking dynamic SSOT counts from `research/stage22_formal_sync/FORMAL_THEOREM_MAP_V3.json`, word count, balanced LaTeX, BibTeX integrity, internal cross-references, pure-LF/no-BOM hygiene, zero forbidden leakage or inflation strings, mathematical invariants, POSIX-sorted `SHA256SUMS`, and optional isolated `pdflatex` + `bibtex` compilation.
- `SHA256SUMS` — POSIX-sorted, pure-LF SHA-256 manifest covering every file in this directory except `SHA256SUMS`.

## Verification Scope Separation (`193 + 8 = 201`, Zero Count-Padding)

- **Dynamic SSOT Source:** `research/stage22_formal_sync/FORMAL_THEOREM_MAP_V3.json`
- **`VERIFIED_IN_CLOUD_CI` (201 total program public declarations across 13 modules):**
  - **193 Approved E1 Baseline declarations across 12 modules:** `177` frozen 11-file baseline (`38` Paper A core + `139` disjoint Companion Note) + `16` in `Stage22_CFO_Unwrap.lean` (`stage22_cfo_unwrap_cert.json`), backed by `454` private helper lemmas (`345 + 109`).
  - **+8 Supplemental Cloud-CI-verified P04 declarations in `Stage22_Stats_BnB_Proofs.lean`:** strictly split-promoted as **4** evaluation-certification bridge theorems (`P04-1`--`P04-4`) in Section 3.4 plus **4** supplemental engineering micro-lemmas (`P04-5`--`P04-8`) in Appendix B, backed by `2` private helper lemmas.
  - **Paper editorial role split across all 201 verified declarations:** **198 theorems**, **1 lemma** (`T1b`: `wrapped_phase_zero_slip_margin`), and **2 demoted propositions** (`Stage22_CFO_NonDeg.deterministic_frontend_host_bound` and `Stage22_CFO_Unwrap.deterministic_frontend_host_prop1`), backed by **456 private helper lemmas** (`345 + 109 + 2`).
  - **Manuscript partition:** **62 declarations across 8 modules** presented in this manuscript (`54` core baseline + `8` split-promoted P04: `59` theorems, `1` lemma, `2` demoted propositions); **139 disjoint frozen-interface theorems** reside in the separate companion note (`publication/stage22_companion_note/`) with zero shared theorems, figures, or tables.
  - **Strictly excluded from the 201 Lean total:** **6 explicit hardware assumptions** (including the non-formalized empirical/model `>= 30 dB` AWGN reliability hypothesis for `CRT(256,255)`).
- **Exact Run/Job IDs & Commit Digests:** Archived in `ARTIFACT_PROVENANCE.md` and `FORMAL_THEOREM_MAP_V3.json` (segregated from `main.tex` and `refs.bib` for double-blind D10 hygiene).
- **Scope:** Lean certificates establish deductive implications of formal hypotheses only — never GPU, real-RF, or downstream empirical model verification.

Strict kernel axiom policy for all 201 verified declarations: `{propext, Classical.choice, Quot.sound}` (zero `sorry`, `admit`, `native_decide`, `bv_decide`, `Lean.ofReduceBool`, or `Lean.trustCompiler`).

## Reproducible Self-Check

No local Lean toolchain is required or invoked. From the repository root:

```sh
python -B publication/stage22_paper_a_v2/check_paper_a_v2.py
```

To skip LaTeX compilation (syntax/citation/hygiene/checksum checks only):

```sh
python -B publication/stage22_paper_a_v2/check_paper_a_v2.py --no-compile
```
