# Paper A v2: Formal Verification and Gauge-Identifiability Theory

Self-contained LaTeX manuscript and automated hygiene/citation checker targeting **ITP / CPP / IEEE TIT**.

## Package Contents

- `main.tex` — Publication-grade manuscript with three embedded vector TikZ figures (`fig:identifiability`, `fig:cfo-unwrap`, `fig:em2-gates`).
- `refs.bib` — Curated bibliography of 54 verified references (48 external, 88.9% external; 24 external works from 2022--2025).
- `check_paper_a_v2.py` — Pure-stdlib Python verifier checking word count, balanced LaTeX, BibTeX integrity, internal cross-references, pure-LF/no-BOM hygiene, zero forbidden leakage or inflation strings, mathematical invariants, POSIX-sorted `SHA256SUMS`, and optional isolated `pdflatex` + `bibtex` compilation.
- `SHA256SUMS` — POSIX-sorted, pure-LF SHA-256 manifest covering every file in this directory except `SHA256SUMS`.

## Verification Scope Separation

- **`VERIFIED_IN_CLOUD_CI` (177 total program theorems across 11 files, 5 green GitHub Actions Lean 4.36.0 runs on pinned `mathlib4 @ fc4f59e5`):**
  - **38 core theorems across 6 modules** presented in this manuscript:
    - `Stage22_CFO_NonDeg.lean` (5 public theorems + 57 private helper lemmas, Cloud CI Run `50314913121`, Job `155202368183`, `-DwarningAsError=true`)
    - `Stage20_Locked.lean` (7 public theorems, Cloud CI Run `50237236911`)
    - `Stage21_LV5.lean` (5 public theorems, Cloud CI Run `50237236911`)
    - `Stage10TheoremSuite.lean` (7 public theorems, Cloud CI Run `50266044723`)
    - `ObservationOperator.lean` (3 public theorems, Cloud CI Run `50266044723`)
    - `Routing.lean` (11 public theorems, Cloud CI Run `46439135970`)
  - **139 disjoint interface-geometry theorems** (Cloud CI Run `47431585826`) factored into a separate companion theory note with zero overlap in theorems, figures, or tables.
- **`PENDING_CLOUD_CI_RUN` (excluded from the 177 verified count):**
  - Additive specification `Stage22_CFO_Unwrap.lean` (Section 5 and Appendix A), covering complex wrapping boundaries, full-burst matched-filter identifiability, the `K4(Z4)` 64-subset census, EM2 holonomy contraction, the noiseless-vs.-`>= 30 dB` `CRT(256,255)` split, and hardware-physics lemmas.

Strict kernel axiom policy for all verified theorems: `{propext, Classical.choice, Quot.sound}` (zero `sorry`, `admit`, `native_decide`, `bv_decide`, or `Lean.ofReduceBool`).

## Reproducible Self-Check

No local Lean toolchain is required or invoked. From the repository root:

```sh
python -B publication/stage22_paper_a_v2/check_paper_a_v2.py
```

To skip LaTeX compilation (syntax/citation/hygiene/checksum checks only):

```sh
python -B publication/stage22_paper_a_v2/check_paper_a_v2.py --no-compile
```
