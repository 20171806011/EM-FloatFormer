# UMT-2 · Whole-String Delayed-Query Memory Undecidability & Sharp Decidability Boundary

**Audit & Closure Package for Theory A (`EMFA_U / E / M / J / A`)**  
**Status:** Complete & Sealed (`40/40` verification stages passed, `0` skipped, assertions ON)  
**Review Target Digest:** `d5637ade466b844a16c22eac4cd0642687f57f3063330339b461c8757d9315ff`

## Overview

This repository contains the complete, independently audited monograph, v2 proof-dependency atlas, exact rational/integer certificate suite, and byte-pinned upstream replay for **UMT-2**: the computability and decidability boundary of the minimum asymptotic storage rate $R_J(T, D)$ for whole-string delayed-query memory over finite rational loss tables $(T, D)$.

Across **21 chapters and 3 appendices**, the closure establishes:
1. **Sharp Arithmetical & Oracle Dichotomy (§§1–7, §§13–18, §20):** For fixed rational $0 < D < 1$ and $r > 0$, $R_J < r$ is $\Sigma^0_1$-complete, $R_J \le r$ and $R_J = r$ are $\Pi^0_2$-complete, uniform constant-error approximation has exact halting-oracle degree $0'$, individual rates realize all and only c.e. degrees, attainment by some finite block is $\Sigma^0_2$-complete, and recognizing computable/rational/algebraic rates is $\Sigma^0_3$-complete—alongside fixed-dimension realizations under unbounded rational precision.
2. **Positive Decidable Frontiers & Minimal Non-Additivity Witnesses (§§8–11, §19):** Finite LPs for $r=0$ and $D=1$; exact fractional-cover / univariate algebraic comparisons for $R_C$, $R_L$, and fixed block $R_b/b$; exact fractional-coloring formula for two-action one-price conflict graphs; minimal $3\times 4\times 2$ and $3\times 2\times 3$ witnesses; binary action dichotomy (2 actions always additive; 3 actions non-additive at $100\times 30\times 3$); and the $50\times 18\times 2$ two-price witness (`§19.6`, prices $\{1/2, 1\}$) across $17/1000 \le D < 28/75$.
3. **Scaled Guard Critical-Scale Threshold (§20.8, §21.3):** Exact analysis of $g_s = \max(g, s\widehat{g})$ separating $s=1/2$, $s_L = \frac{67H-252}{105H-810}$, and $a > s_L$, plus the sharp $1/2$ uniform absolute-error threshold for estimating $a$.
4. **Reconstruction Metrics & Fixed- vs. Input-Cutpoint Separation Below $L$ (§21):** Complete separation between one-price Hamming loss (always decidable and additive) and fixed two-price metrics $\{L, H\}$ ($0 < L < D < H \le 2L$, `Theorem Metr`), the exact bandwidth criterion $\sup_t t\eta(t) < \infty$, and the **Fixed- vs. Input-Cutpoint Separation Theorem below $L$ (`§21.5`)** for $0 < D < L < H < 2L$:
   - Fixed rational $r > 0$ (and $D = 0$): decidable (unconditional on `S`).
   - Input $(T, r)$: $R_J < r$ is $\Sigma^0_1$-complete, $R_J \ge r$ is $\Pi^0_1$-complete, and constant-error $e > 0$ approximation has degree $0'$ (**conditional on `S` via §7.5**).

## Repository Layout & Deliverables

| Path | Description |
|---|---|
| `UMT2_DECIDABILITY_MONOGRAPH.md` | Authoritative 21-chapter + 3-appendix monograph (`438,312` bytes, deterministic UTF-8/LF) |
| `UMT2_DECIDABILITY_MONOGRAPH.html` | Self-contained 100% offline HTML reader (`973,658` bytes, zero external URLs/scripts/fonts) |
| `UMT2_ACCEPTANCE_MATRIX.md` | Brutally honest acceptance matrix & claim-by-claim scope boundaries |
| `FINAL_CLOSURE_REPORT.md` | Publication-grade closure report (dichotomy, DAG v2, audits, proved/open disposition) |
| `codex_final_report.md` | Truthful handoff & closure record from the stopped Codex `persistent` session |
| `STATUS.json` | Machine-readable release status & pinned SHA-256 metadata |
| `REPLAY.json` | Deterministic replay receipt (`15` upstream LF matches / `3,938,338` calls + `40/40` local stages) |
| `UMT2_SHA256SUMS.txt` | Sorted SHA-256 release manifest sealing all deliverable artifacts |
| `stages/` | Source chapters `M2_*`, `M3_*`, v2 dependency atlas `M0_dependency_graph.{md,json}`, `M0_replay.json`, referee reports `M1_*` / `M4_*`, and front/back matter `M5_*` |
| `repro/` | One-command runner `run_all_umt2.py`, deterministic builders, exact `Fraction`/integer `check_*.py` verifiers, and `source_graph.py` |
| `certificates/` | 19 deterministic JSON certificates (`game_*`, `power_*`, `orbit_*`, `counter_*`, `mixed_*`, `loop_*`, `boundary_tables.json`, `two_questions.json`, `guard_path.json`, `binary_24.json`, `binary_100.json`, `two_prices_50.json`, `metrics_54.json`) |
| `source_archive/` | Byte-pinned immutable upstream `.typ`, `.py`, `.md`, and `.zip` snapshots + `MANIFEST.json` |

## One-Command Offline Verification

Run from the repository root using CPython 3.12+ with isolated mode (`-I`), no bytecode (`-B`), UTF-8 (`-X utf8`), and **assertions enabled** (running with `-O` or `-OO` is explicitly rejected):

```powershell
python -IB -X utf8 repro/run_all_umt2.py
```

Expected final output:
- `PASS: <N> sealed files; two independent review target receipts`
- `UMT2 RELEASE 100% PASS: 40/40 stages; 0 skipped; assertions ON`

Individual deterministic tools and checks:
```powershell
python -IB -X utf8 repro/build_umt2_monograph.py --check
python -IB -X utf8 repro/build_umt2_html.py --check
python -IB -X utf8 repro/check_dependency_graph.py
python -IB -X utf8 repro/check_guard.py
python -IB -X utf8 repro/check_two_prices.py
python -IB -X utf8 repro/check_metrics.py
python -IB -X utf8 repro/check_cutpoint_separation.py
python -IB -X utf8 repro/check_sources.py
python -IB -X utf8 repro/check_release.py
```

## Honest Scope & External Premises

- **External premise (`S`):** Hardness results labeled `S` reduce from the effective promise theorem of Bowen, Chapman, and Vidick (*The Aldous–Lyons Conjecture II*, Theorem 2.31) via §2.1 (`outside_game_theorem_reproved: false`). S-independent routes (such as §17.4, §18.7, §20.8 / §21.3 critical-scale $0'$ threshold, and §21.5 fixed-$r$ / $D=0$ decidability) are explicitly separated in the monograph, v2 DAG, and acceptance matrix.
- **No proof-assistant formalization:** `proof_assistant_formalized: false` (Lean/Mathlib formalization is deferred; all computational verification uses isolated exact integer and `Fraction` arithmetic).
- **Upstream wrapper adaptation:** Unmodified `check_bundle.py` wrappers fail on Windows due to CRLF serialization and POSIX `resource` imports (`native_wrappers_pass: false`); `repro/platform_io.py` supplies pure LF/timing transport without altering any mathematical logic or outputs, achieving `15/15` byte-exact LF matches across `3,938,338` upstream check calls.
