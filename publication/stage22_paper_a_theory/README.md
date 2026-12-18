# Stage 22 Paper A — Formal Theory, Lean 4.36.0 Verification Map & Prior-Work Audit

**Package Identifier:** `stage22-paper-a-v1`  
**Repository Base Commit:** `dad4d52c` (working branch `stage22/theory`)  
**Formal Verification Target:** Lean `4.36.0` + pinned `mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842`  
**Strict Kernel Axiom Policy:** `{propext, Classical.choice, Quot.sound}` (zero `sorry`, `admit`, `native_decide`, `bv_decide`, `Lean.ofReduceBool`)

---

## Package Contents

| File | Purpose |
|---|---|
| [`PAPER_A_MANUSCRIPT.md`](PAPER_A_MANUSCRIPT.md) | Publication-ready Paper A formal theory monograph in Markdown (Abstract, Sections 1–7, verified References). |
| [`PAPER_A_MANUSCRIPT.tex`](PAPER_A_MANUSCRIPT.tex) | Compilable LaTeX monograph mirroring `PAPER_A_MANUSCRIPT.md` (standard `article` + `amsmath`/`amssymb`/`amsthm`/`booktabs`/`tabularx`/`hyperref`). |
| [`build_theorem_map.py`](build_theorem_map.py) | Pure-stdlib, read-only static provenance mapper scanning all `.lean` files under `research/`, `.github/workflows/*.yml`, and `docs/ci_certs/` (zero local `lean`/`lake`/`elan` invocation). |
| [`THEOREM_TO_AXIOM_MAP.json`](THEOREM_TO_AXIOM_MAP.json) | Deterministic machine-readable index of all `28` `.lean` files (`27` unique), `28,505` physical LOC (`28,161` unique), `514` public `theorem`/`lemma` declarations (`490` unique), exact LF/CRLF SHA-256 digests, and Cloud CI vs. Static-Only classifications. |
| [`THEOREM_TO_AXIOM_MAP.md`](THEOREM_TO_AXIOM_MAP.md) | Human-readable provenance report, 4-run Cloud CI ledger, 26 flagship Paper A theorems, Stage 12 `C1–C5` summary, and complete 514-declaration index. |
| [`LV5_DEC17_BRANCH_STATUS.md`](LV5_DEC17_BRANCH_STATUS.md) | Independent read-only git object audit of `b4ef0414` (`LV5 R30`), documenting the `Lean.ofReduceBool` (`bv_decide`) quarantine and exact separation from Cloud-CI-verified `dad4d52c` theorems (`Stage21_LV5.lean`, Run `50237236911`). |
| [`ZENODO_5PAPER_OVERLAP_MATRIX.md`](ZENODO_5PAPER_OVERLAP_MATRIX.md) | Contribution overlap and incremental novelty matrix against the 5 commit-pinned Zenodo preprints (`origin/main:papers/lv5-dec13/` at `a603b948`, `01-online-memory` through `05-safe-revision`) plus companion `papers/reversible-clock/retention-recomputation.pdf` (`ccd53774`). |
| [`tests/test_paper_a_integrity.py`](tests/test_paper_a_integrity.py) | Automated verification suite enforcing deterministic regeneration, verbatim file/line/SHA-256 provenance, zero local Lean claims, repository hygiene, balanced LaTeX, and exact `SHA256SUMS` checks. |
| [`SHA256SUMS`](SHA256SUMS) | SHA-256 manifest covering every file in `publication/stage22_paper_a_theory/` (excluding `SHA256SUMS` itself). |

---

## Verified Repository Metrics (`HEAD @ dad4d52c`)

- **Lean Files:** `28` total (`27` unique; `research/stage14_open_signal/v2j_c_fork_lean_tight/ForkCert.lean` is a byte-identical copy of `v2j_c_fork_lean/ForkCert.lean`).
- **Physical Lean LOC:** `28,505` raw (`28,161` unique; `24,657` non-empty comment-stripped code LOC).
- **Public Propositions (`theorem` + `lemma`):** `514` raw (`504` `theorem` + `10` `lemma`), **`490` unique** (strictly separated from LOC, `326` `private` proof helpers, and `404` definitions).
- **Explicit `#print axioms` Targets:** `492` raw (`468` unique; 1:1 with public declarations across `27/28` files; `Stage8Math/Prelude.lean` prints 27 root theorems).
- **`VERIFIED_IN_CLOUD_CI`:** **`172` theorems across `10` files**, backed by 4 indexed green GitHub Actions Lean `4.36.0` runs:
  - Run `50237236911` (`109ed661`, `stage20-21-lean.yml`): `Stage20_Locked.lean` (`7`) + `Stage21_LV5.lean` (`5`) = `12`.
  - Run `47431585826` (`f4a5ed8c`, `stage12-math-lean.yml`, JSON certs in `docs/ci_certs/stage12_math/`): `C1..C5` = `139`.
  - Run `50266044723` (`dad4d52c`, `stage10-lean-and-audit.yml`): `Stage10TheoremSuite.lean` (`7`) + `ObservationOperator.lean` (`3`) = `10`.
  - Run `46439135970` / Job `141919101950` (`9512732e`, `lean-and-audit.yml`): `Routing.lean` = `11`.
- **`STATIC_ONLY_NEEDS_CI_CHECK`:** **`342` raw (`318` unique) declarations across `18` files** (`Stage19_20_EMTheorems.lean` `7`, Stage 8–9A `184`, Stage 14 `v2j_c_*` `151` raw / `127` unique).
- **Banned Tokens & BOMs:** `0` banned tokens (`sorry`, `admit`, `native_decide`, `bv_decide`, `axiom`, `unsafe`) and `0` UTF-8 BOMs across all 28 `.lean` files.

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
