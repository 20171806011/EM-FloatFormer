# Stage 22 Paper A — Formal Theory, Lean 4.36.0 Verification Map & Prior-Work Audit

**Package Identifier:** `stage22-paper-a-v2`  
**Repository Base Commit:** `ea054e42` (working branch `stage22/fix-paper-a`; upstream Stage 10–21 anchor `dad4d52c`)  
**Formal Verification Target:** Lean `4.36.0` + pinned `mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842`  
**Strict Kernel Axiom Policy:** `{propext, Classical.choice, Quot.sound}` (zero `sorry`, `admit`, `native_decide`, `bv_decide`, `Lean.ofReduceBool`)

---

## Package Contents

| File | Purpose |
|---|---|
| [`PAPER_A_MANUSCRIPT.md`](PAPER_A_MANUSCRIPT.md) | Publication-ready Paper A formal theory monograph in Markdown (Abstract, Sections 1–7, verified References). |
| [`PAPER_A_MANUSCRIPT.tex`](PAPER_A_MANUSCRIPT.tex) | Compilable LaTeX monograph mirroring `PAPER_A_MANUSCRIPT.md` (standard `article` + `amsmath`/`amssymb`/`amsthm`/`booktabs`/`tabularx`/`hyperref`). |
| [`build_theorem_map.py`](build_theorem_map.py) | Pure-stdlib, read-only static provenance mapper scanning all `.lean` files under `research/`, `.github/workflows/*.yml`, and `docs/ci_certs/` (zero local `lean`/`lake`/`elan` invocation). |
| [`THEOREM_TO_AXIOM_MAP.json`](THEOREM_TO_AXIOM_MAP.json) | Deterministic machine-readable index of all `29` `.lean` files (`28` unique), `29,991` physical LOC (`29,647` unique), `519` public `theorem`/`lemma` declarations (`495` unique), explicit 2×2 visibility × keyword breakdown, exact LF/CRLF SHA-256 digests, and Cloud CI vs. Static-Only classifications. |
| [`THEOREM_TO_AXIOM_MAP.md`](THEOREM_TO_AXIOM_MAP.md) | Human-readable provenance report, 5-run Cloud CI ledger, 31 flagship Paper A theorems, Stage 12 `C1–C5` summary, and complete 519-declaration index. |
| [`LV5_DEC17_BRANCH_STATUS.md`](LV5_DEC17_BRANCH_STATUS.md) | Independent read-only git object audit of `b4ef0414` (`LV5 R30`), documenting the `Lean.ofReduceBool` (`bv_decide`) quarantine and exact separation from Cloud-CI-verified `dad4d52c` theorems (`Stage21_LV5.lean`, Run `50237236911`). |
| [`ZENODO_5PAPER_OVERLAP_MATRIX.md`](ZENODO_5PAPER_OVERLAP_MATRIX.md) | Contribution overlap and incremental novelty matrix against the 5 commit-pinned Zenodo preprints (`origin/main:papers/lv5-dec13/` at `a603b948`, `01-online-memory` through `05-safe-revision`) plus companion `papers/reversible-clock/retention-recomputation.pdf` (`ccd53774`). |
| [`tests/test_paper_a_integrity.py`](tests/test_paper_a_integrity.py) | Automated verification suite enforcing deterministic regeneration, verbatim file/line/SHA-256 provenance, zero local Lean claims, repository hygiene, balanced LaTeX, and exact `SHA256SUMS` checks. |
| [`SHA256SUMS`](SHA256SUMS) | SHA-256 manifest covering every file in `publication/stage22_paper_a_theory/` (excluding `SHA256SUMS` itself). |

---

## Verified Repository Metrics (`HEAD @ ea054e42`)

- **Lean Files:** `29` total (`28` unique; `research/stage14_open_signal/v2j_c_fork_lean_tight/ForkCert.lean` is a byte-identical copy of `v2j_c_fork_lean/ForkCert.lean`).
- **Physical Lean LOC:** `29,991` raw (`29,647` unique; `25,872` raw / `25,590` unique non-empty comment-stripped code LOC).
- **2×2 Visibility × Keyword Breakdown (`theorem` + `lemma`):**
  - **Public (exported):** `519` raw (`509` `theorem` + `10` `lemma`), **`495` unique** (`485` `theorem` + `10` `lemma`).
  - **`private` helpers:** `383` (`8` `theorem` + `375` `lemma`, including `57` in `Stage22_CFO_NonDeg.lean`); `0` `protected`.
  - **Grand total:** `902` raw (`878` unique), equivalently `517` raw (`493` unique) `theorem` + `385` `lemma` by keyword, strictly separated from LOC and `438` raw (`424` unique) definitions.
- **Explicit `#print axioms` Targets:** `497` raw (`473` unique; 1:1 with public declarations across `28/29` files; `Stage8Math/Prelude.lean` prints 27 root theorems).
- **`VERIFIED_IN_CLOUD_CI`:** **`177` theorems across `11` files**, backed by `5` indexed green GitHub Actions Lean `4.36.0` runs:
  - Run `50314913121` / Job `155202368183` (`ea054e42`, `stage22-cfo-nondeg-lean.yml`, `-DwarningAsError=true`): `Stage22_CFO_NonDeg.lean` = `5` public theorems (`+ 57` private lemmas).
  - Run `50237236911` (`109ed661`, `stage20-21-lean.yml`): `Stage20_Locked.lean` (`7`) + `Stage21_LV5.lean` (`5`) = `12`.
  - Run `47431585826` (`f4a5ed8c`, `stage12-math-lean.yml`, JSON certs in `docs/ci_certs/stage12_math/`): `C1..C5` = `139`.
  - Run `50266044723` (`dad4d52c`, `stage10-lean-and-audit.yml`): `Stage10TheoremSuite.lean` (`7`) + `ObservationOperator.lean` (`3`) = `10`.
  - Run `46439135970` / Job `141919101950` (`9512732e`, `lean-and-audit.yml`): `Routing.lean` = `11`.
- **`STATIC_ONLY_NEEDS_CI_CHECK`:** **`342` raw (`318` unique) declarations across `18` files** (`Stage19_20_EMTheorems.lean` `7`, Stage 8–9A `184`, Stage 14 `v2j_c_*` `151` raw / `127` unique).
- **Banned Tokens & BOMs:** `0` banned tokens (`sorry`, `admit`, `native_decide`, `bv_decide`, `axiom`, `unsafe`) and `0` UTF-8 BOMs across all 29 `.lean` files.

---

## Reproducible Verification Commands (No Local Lean Required)

Run from the repository root with bytecode disabled (`-B`) so no `__pycache__` artifacts are written:

```sh
python -B publication/stage22_paper_a_theory/build_theorem_map.py --check
python -B -m unittest -v publication.stage22_paper_a_theory.tests.test_paper_a_integrity
```

---

## Non-Negotiable Scope & Epistemic Boundaries

1. **Zero Local Lean Compilation Claimed**: All formal proofs are verified by GitHub Actions Cloud CI (`Lean 4.36.0` + `mathlib4 @ fc4f59e5`) as indexed above; this Stage 22 package performs static read-only inspection only.
2. **Offline RF Archive Only**: Hardware SDR verifications referenced in Section 2 originate strictly from `research/stage21_realrf_archive/results/stage21_o_results.json` (`HISTORICAL_OFFLINE_ARCHIVE` / `ARCHIVE_REPLAY`, `IS_BLIND = false`, `FRESH_SHIELDED_OTA_8_4_8_PENDING`, `ZERO_FABRICATED_JOULES = true`).
3. **Strict Separation of Theorems from Empirical LLM Runs**: Formal Lean theorems deduce exact consequences of their stated mathematical hypotheses and make no universal impossibility claim over unconstrained neural architectures.
