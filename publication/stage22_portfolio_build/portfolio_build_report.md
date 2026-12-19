# Stage 22 Portfolio Build & Cross-Submission Audit Report

- **Package ID:** `EMFF-S22-Q27-PORTFOLIO-BUILD-v1`
- **Verdict:** **`AUDIT_BLOCKED (7_BLOCKERS)`**
- **Compile Mode:** `pdflatex_2pass_bibtex` (`tex_flavor=miktex`, `pdflatex=True`, `bibtex=True`)
- **Selected Manuscripts:** `3` (missing canonical roles: `['companion_frozen_note']`)
- **Blockers / Warnings:** `7` / `1`
- **Gates:** `syntax=True`, `bib_policy=False`, `hygiene=False`, `overlap_clean=False`
- **Compiled TeX:** `2/2` (`overfull_hboxes=3`)

## Discovered Manuscripts

| Role | Path | Format | Syntax | Undef Ref / Cite | Unused Lbl | Ext. Ratio | Max Ext. Yr | Hygiene Hits | Compile |
| :--- | :--- | :---: | :---: | :---: | ---: | ---: | :---: | ---: | :--- |
| `main_ml_paper` | `publication/stage22_omnibus/EM_FLOATFORMER_MAIN_PAPER_SKELETON.md` | `md` | `OK` | 0/0 | 0 | 0.5909 | 2015 | 82 | `non_tex_manuscript` |
| `paper_a_formal` | `publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.tex` | `tex` | `OK` | 0/0 | 0 | 0.4286 | 2015 | 38 | `OK (19p, oh=3)` |
| `paper_b_real_rf` | `publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.tex` | `tex` | `OK` | 0/0 | 0 | 0.9000 | 2011 | 1 | `OK (11p, oh=0)` |

## Pairwise Zero-Overlap Matrix

| Role A | Role B | Shared Thms | Shared Tables | Shared Figs | Clean |
| :--- | :--- | ---: | ---: | ---: | :---: |
| `main_ml_paper` | `paper_a_formal` | 0 | 0 | 0 | `OK` |
| `main_ml_paper` | `paper_b_real_rf` | 0 | 0 | 0 | `OK` |
| `paper_a_formal` | `paper_b_real_rf` | 0 | 0 | 0 | `OK` |

## v3.1 Cross-Paper Consistency Hook

- Verdict: **`ARCHIVE_INTEGRITY_FAIL`** (`blockers=7`, `pending=7`, `allowed_ci_theorems=177`)
