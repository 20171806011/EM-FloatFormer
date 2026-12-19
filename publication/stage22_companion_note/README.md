# Companion Short Theory Note — Frozen-Interface Geometric Obstructions (`Stage12Math.C1..C5`)

**Package ID:** `stage22-companion-frozen-note-v1`
**Target Venue Class:** TMLR / Theory Workshop (Short Theory Note)
**Scope Classification:** `FROZEN_INTERFACE_ONLY` (`implies_lora_impossibility = false`)
**Formal Target:** Lean `4.36.0` + pinned `mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
**Cloud CI Verification:** Run `47431585826` (`f4a5ed8ccd600c6291027b78af9cf9ae9eb8e63a`, `.github/workflows/stage12-math-lean.yml`, `-DwarningAsError=true`)
**Strict Kernel Axiom Whitelist:** `{Classical.choice, Quot.sound, propext}` (zero `sorry`, `admit`, `native_decide`, `bv_decide`, `implemented_by`, `unsafe`, `axiom`)

---

## Purpose & Portfolio Separation

This directory stands as a self-contained Day-0 short theory note isolating the **`139` public theorems** (`158` private lemmas, `297` total declarations, `13,259` physical LOC, `11,827` comment-stripped code LOC) of **`Stage12Math.C1..C5`** across five Cloud-CI-verified Lean `4.36.0` modules. Program-wide theorem totals across all verified modules are tracked dynamically in `research/stage22_formal_sync/FORMAL_THEOREM_MAP_V3.json` (zero hardcoded total denominators in manuscript prose).

- **Zero overlap with Paper A v2 (Signal-Level Formal Theory):** Paper A v2 (`publication/stage22_paper_a_v2/`) holds the separate signal-level, CFO-unwrapping, and exact statistical gate formal modules tracked in `FORMAL_THEOREM_MAP_V3.json`. Zero theorem identifiers, labels, or main tables are shared.
- **Zero overlap with Paper B v2 (Hardware Archive Replay):** Zero real-SDR corpus inventories, AUROC/ECE/Brier/matched-`k` replay tables, or hardware figures appear here.
- **Zero overlap with Main ML Paper v2:** Zero end-to-end empirical adaptation results, codec/curriculum runs, or sealed-split evaluations appear here.
- **Zero overlap with Prior Five Finite-State Memory Preprints:** None of `01-online-memory` through `05-safe-revision` (or reversible-clock retention/recomputation) proves any `C1..C5` theorem.

## Explicit Scope Boundary (Not a LoRA Impossibility Result)

Every theorem in `Stage12Math.C1..C5` deduces consequences strictly from its frozen-interface hypothesis tuple (`H_C1..H_C5`): parameter-free RMSNorm on affine writes, rank-`<=1` affine writes against fixed readout normals, spherical-square simplex parameterization under smoothed CE, final pre-RMSNorm additive writes / static 2-column windows / asymmetric logistic weights, and diagonal complex operators / Gram-factoring readouts. `main.tex` Theorem 2.1 (`cn:thm:scope-boundary`) proves constructive escape witnesses for every single module under constant-norm lifts, rank-2 updates, Softmax CE with weight-tied attention, prompt routing / norm-balanced orthogonal columns / equalized weights, and non-diagonal mixing / mixed complex probes. No universal impossibility claim for trainable LoRA adaptation is made.

## Package Contents

| File | Purpose |
| :--- | :--- |
| `main.tex` | Double-blind-clean TMLR / Workshop LaTeX manuscript (Abstract, Sections 1--6, complete 139-theorem index in Appendix A, 39 cited external references). |
| `refs.bib` | 39 verified external references: 37 published `2022--2025` (`94.9%`) plus 2 classic phase-retrieval anchors (`conca2015injectivity`, `vinzant2015frame`). |
| `theorem_manifest.json` | Deterministic machine-readable manifest of all 5 Lean modules, 139 public theorems with exact line numbers, axiom checks, and dual SHA-256 digests. |
| `check_companion_note.py` | Pure-stdlib standalone checker verifying theorem parity, zero overlap with Paper A/B/Main, zero internal leaks, LaTeX/BibTeX integrity, numerical spot-checks, pure-LF/no-BOM/finite-JSON hygiene, and `SHA256SUMS`. |
| `tests/test_companion_note.py` | `unittest` suite running full package checks plus poison-pill negative tests confirming detectors catch leaks, overlap, overclaims, broken citations, CRLF/BOM, and non-finite JSON. |
| `SHA256SUMS` | POSIX-sorted SHA-256 manifest covering every file in `publication/stage22_companion_note/` except `SHA256SUMS` itself. |

## Dual SHA-256 Reconciliation Note (`C1..C5`)

Across all five `.lean` source files, `research/stage22_evidence/FORMAL_THEOREM_MAP.json` records **LF-normalized** SHA-256 digests (`sha256_lf`), whereas `docs/ci_certs/stage12_math/stage12_math_C1..C5.json` record **raw CRLF checkout** SHA-256 digests (`sha256_raw_crlf`). Both match `5/5` identically and are stored side-by-side in `theorem_manifest.json`:

| Module | Pub | Priv | LOC | Code LOC | `sha256_lf` (12) | `sha256_raw_crlf` (12) |
| :--- | ---: | ---: | ---: | ---: | :--- | :--- |
| `C1_RMSNormSaturation.lean` | 38 | 47 | 4,292 | 3,906 | `3f3aa6a804e5` | `3c8a3cc33c76` |
| `C2_NumeralManifold.lean` | 9 | 50 | 2,021 | 1,793 | `ca05d40ac7af` | `a919924fc6c5` |
| `C3_SimplexSaddleSoftmax.lean` | 38 | 21 | 2,831 | 2,545 | `e04141372c2e` | `f57b9339bcf7` |
| `C4_WriteCollisionWindow.lean` | 37 | 5 | 1,370 | 1,146 | `2b9527958871` | `3ec1e851bee4` |
| `C5_PhaseBlindCoherentLift.lean` | 17 | 35 | 2,745 | 2,437 | `04bcd0450725` | `2d8b47f6b371` |
| **Total** | **139** | **158** | **13,259** | **11,827** | 5/5 match | 5/5 match |

## Reproducible Verification Commands (No Local Lean Required)

Run from the repository root with `-B` (prevents `__pycache__` generation):

```sh
python -B publication/stage22_companion_note/check_companion_note.py
python -B -m unittest -v publication.stage22_companion_note.tests.test_companion_note
```

All formal proof checking was executed in GitHub Actions Cloud CI (`Lean 4.36.0`); this package performs static read-only inspection and pure-stdlib numerical spot-checks only.
