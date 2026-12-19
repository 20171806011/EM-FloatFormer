# EM-FloatFormer — Main ML Paper Skeleton (`stage22_main_ml_v2`)

Status: **`MAIN_ML_V2_SKELETON_READY_WAVE_B_PENDING`** (zero fabricated Wave-B metrics; V1 `blind64` remains `SEALED_UNTOUCHED`).

This package is the zero-overlap, double-blind-clean **Main ML Paper Skeleton** targeting **NeurIPS / ICLR Main** (Outcomes Alpha/Beta, with `S5` + `Track 1D`) or **TMLR / NeurIPS D&B** (Outcome Gamma). It leaves `publication/stage22_omnibus/` and all frozen companion manuscripts untouched.

## Contents

| File | Purpose |
| :--- | :--- |
| `main.tex` | Double-blind LaTeX skeleton with pre-authored Alpha/Beta/Gamma abstract & conclusion templates, `\RowZero` (`solve_sealed_table_rule_host`) on every 1A/1B-T/1C/1D table, segregated `B-Cont-Fixed` / `Herm16` / `B-Cont-Adapt` / `Track 1D` tables, `0.5`-page L4 Roofline table (`3.712x` refuted, `49.50 MiB/page` FP32 GDN cache, `B=4+S_sys` parity), verbatim Phase-1 + live `c63` negative controls, and explicit `\PENDING{WAVE_B_...}` macros |
| `refs.bib` | Verified `2022--2026` external ML, Systems, Reasoning, RF Foundation Model, Complex-Valued Transformer, and Formal-Proving BibTeX entries (`76` external, `79` total), plus `3` separated companion-manuscript entries |
| `ARTIFACT_PROVENANCE.md` | Separated internal provenance ledger (commit hashes, Cloud-CI run IDs, receipt SHA-256 digests, CU accounting, Round-2 Joint Sign-Off #58 reconciliation, zero-overlap matrix, and `\PENDING{WAVE_B_...}` receipt map) |
| `check_main_ml_v2.py` | Zero-dependency stdlib verifier (LF/BOM/JSON/host-path/email/internal-leak/BibTeX/LaTeX-balance/Row-0/Roofline/Alpha-Beta-Gamma/`SHA256SUMS` audit) |
| `tests/test_main_ml_v2.py` | Unit + poison-pill regression suite for `check_main_ml_v2.py` |
| `SHA256SUMS` | POSIX-sorted pure-LF SHA-256 digests covering all files in this directory (excluding `SHA256SUMS`) |

## Build & Verify

```bash
# Self-check (read-only, no __pycache__)
python -B publication/stage22_main_ml_v2/check_main_ml_v2.py

# Unit & poison-pill test suite
python -B -m unittest -v publication/stage22_main_ml_v2/tests/test_main_ml_v2.py

# Optional LaTeX compilation (when TeX Live is installed)
cd publication/stage22_main_ml_v2 && pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
```

## Non-Negotiable Rules

1. Never remove a `\PENDING{WAVE_B_...}` macro without a SHA-256-verified Wave-B receipt linked in `ARTIFACT_PROVENANCE.md`.
2. Never place commit hashes, Cloud-CI Run IDs, tool/fleet names, compute-unit balances, host paths, usernames, or emails into `main.tex` or `refs.bib`.
3. Never merge `B-Cont-Fixed`, `Herm16`, `B-Cont-Adapt`, and `Track 1D` into one table block, and never omit `Row 0: solve_sealed_table_rule_host`.
