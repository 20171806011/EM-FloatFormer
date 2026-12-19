# Paper A v2: Formal Verification and Gauge-Identifiability Theory

Self-contained LaTeX manuscript and automated hygiene/citation checker targeting **ITP / CPP / IEEE TIT**.

## Package Contents

- `main.tex` — Publication-grade manuscript with three embedded vector TikZ figures (`fig:identifiability`, `fig:cfo-unwrap`, `fig:em2-gates`).
- `refs.bib` — Curated bibliography of 55 verified references (48 external, 87.3% external; 24 external works from 2022--2025).
- `check_paper_a_v2.py` — Pure-stdlib Python verifier checking word count, balanced LaTeX, BibTeX integrity, internal cross-references, pure-LF/no-BOM hygiene, zero forbidden leakage or inflation strings, mathematical invariants, POSIX-sorted `SHA256SUMS`, and optional isolated `pdflatex` + `bibtex` compilation.
- `SHA256SUMS` — POSIX-sorted, pure-LF SHA-256 manifest covering every file in this directory except `SHA256SUMS`.

## Verification Scope Separation

- **`VERIFIED_IN_CLOUD_CI` (193 total program public declarations across 12 modules: `177` frozen 11-file baseline + `16` in `Stage22_CFO_Unwrap.lean`, pinned `mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):**
  - **Paper editorial role split across all 193 verified declarations:** **190 theorems**, **1 lemma** (`T1b`: `wrapped_phase_zero_slip_margin`), and **2 demoted propositions** (`Stage22_CFO_NonDeg.deterministic_frontend_host_bound` and `Stage22_CFO_Unwrap.deterministic_frontend_host_prop1`), backed by **454 private helper lemmas** (`345` baseline + `109` in `Stage22_CFO_Unwrap.lean`).
  - **Strictly excluded from the 193 Lean total:** **6 explicit hardware assumptions** (including the non-formalized empirical/model `>= 30 dB` AWGN reliability hypothesis for `CRT(256,255)`).
  - **54 core declarations across 7 modules** presented in this manuscript (`51` theorems, `1` lemma, `2` demoted propositions):
    - `Stage22_CFO_Unwrap.lean` (`16` public declarations in editorial role split `14 + 1 + 1` + `109` private helper lemmas; standalone workflow `Stage 22 CFO Unwrap & Hardware Appendix Lean 4.36.0 Verification`, Cloud CI Run `50444329180`, Job `155647741376`, `-DwarningAsError=true`, certificate `stage22_cfo_unwrap_cert.json`)
    - `Stage22_CFO_NonDeg.lean` (`5` public declarations: `4` theorems + `1` demoted proposition + `57` private helper lemmas; Cloud CI Run `50314913121`, Job `155202368183`, `-DwarningAsError=true`; green follow-up Run `50444329234`)
    - `Stage20_Locked.lean` (`7` public theorems, Cloud CI Run `50237236911`)
    - `Stage21_LV5.lean` (`5` public theorems, Cloud CI Run `50237236911`)
    - `Stage10TheoremSuite.lean` (`7` public theorems, Cloud CI Run `50266044723`; green follow-up Run `50447271747` — **not** the proof source of `Stage22_CFO_Unwrap.lean`)
    - `ObservationOperator.lean` (`3` public theorems, Cloud CI Run `50266044723`)
    - `Routing.lean` (`11` public theorems, Cloud CI Run `46439135970`)
  - **139 disjoint interface-geometry theorems** (Cloud CI Run `47431585826`) factored into a separate companion theory note with zero overlap in theorems, figures, or tables.
- **Noiseless vs. Noisy `CRT(256,255)` Separation:** Algebraic coprime two-lag CRT uniqueness is verified inside `Stage22_CFO_Unwrap.dyadic_ladder_unwrapping` (Run `50444329180`); the `>= 30 dB` AWGN reliability threshold remains an unformalized empirical/model hypothesis excluded from the 193 Lean total.
- **Scope:** Lean certificates establish deductive implications of formal hypotheses only — never GPU or real-RF verification.

Strict kernel axiom policy for all 193 verified declarations: `{propext, Classical.choice, Quot.sound}` (zero `sorry`, `admit`, `native_decide`, `bv_decide`, or `Lean.ofReduceBool`).

## Reproducible Self-Check

No local Lean toolchain is required or invoked. From the repository root:

```sh
python -B publication/stage22_paper_a_v2/check_paper_a_v2.py
```

To skip LaTeX compilation (syntax/citation/hygiene/checksum checks only):

```sh
python -B publication/stage22_paper_a_v2/check_paper_a_v2.py --no-compile
```
