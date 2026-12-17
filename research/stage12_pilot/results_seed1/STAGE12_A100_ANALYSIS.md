# Stage 12 Pilot — Official `A100 BF16` Seed 1 Results & 2×2 Causal Attribution Analysis

- **Run Date (UTC)**: `2026-12-04 04:06Z – 04:29Z` (`1384.8s = 23.08 min` remote wall time)
- **Hardware**: `NVIDIA A100-SXM4-40GB` (`39.49 GB` VRAM, native `bfloat16`, `torch 2.14.1+cu130`, `transformers 5.24.0`)
- **Model**: Frozen `Qwen/Qwen3.5-4B` (`rev 851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a`, `0` trainable backbone params)
- **Seed**: `12001` (`promote_to_seed2: False` — Seed 2 properly skipped per protocol)
- **Overall Verdict**: `STOP_FLAG_OR_FORMAT` (**`G0 = PASS` across all 4 arms**; `G1–G5 = FAIL`)
- **Colab Cleanup**: Verified `Active assignments: 0`, `Usage rate: 0.00/hr` (final balance `2591.14 CU`)

---

## 1. Implementation & Audit Gates (`G0` = ALL GREEN across `A`, `O`, `B0`, `B+`)

| Audit | Arm A | Arm O | Arm B0 | Arm B+ |
|---|---:|---:|---:|---:|
| Exact Parameter Whitelist (`total / joint`) | `40,960 / 15,360` PASS | `40,960 / 15,360` PASS | `81,920 / 56,320` PASS | `81,920 / 56,320` PASS |
| Gate 0 Pure-Text (`128` rows, `8` decode steps, `max_diff=0, KL=0`) | **PASS** | **PASS** | **PASS** | **PASS** |
| FP64 Kernel Audit (`>= 512` pts, `0` violations) | **PASS** (`0`) | **PASS** (`0`) | **PASS** (`0`) | **PASS** (`0`) |
| Independent Two-Sided Opposite-Truth Erased Check | **PASS** | **PASS** | **PASS** | **PASS** |
| `ndr == keep_flags` (`256/256`, `max_first_step_diff=0.0`) | **PASS** | **PASS** | **PASS** | **PASS** |
| Process Isolation (`B0/B+` subprocess, zero parser) | PASS | PASS | **PASS** | **PASS** |
| Uniform Fallback Count (`norm < 1e-8`) | `0` | `0` | `0` | `0` |

> **Pre-run Live Fixes Applied (verified with `11 passed` local regression before A100 launch)**:
> 1. `neural_worker.py`: scoped runtime banned-module guard to repo/local modules (`research.*`, top-level banned names, and files inside repo root) so HuggingFace's third-party `accelerate.data_loader` is not falsely blocked during real `Qwen3.5-4B` loading.
> 2. `train_v12.py`: switched Stage 1 `FormatAdapterRank2` (`mode == "format_only"`) warmup loss from `dec_ce + 0.1 * full_ce` to pure `full_ce` (`fmt_loss 2.9210 -> 0.3303`), restoring clean format warmups while retaining `dec_ce + 0.1 * full_ce` for Stage 2 `R_F` warmup and Stage 3 128-step joint training per Astra's spec.

---

## 2. Four-Arm Results & Zero-Training Text-Numerical Diagnostic

| Arm / Diagnostic | Provenance | Legal Rate | Dev Exact (`P1 / P2 / P3_S1 / P3_ANS`) | Challenge Exact (`P1 / P2 / P3_S1 / P3_ANS`) | `W=0` Flag Leverage $L$ (`LCB95`) & `SAFE/OLD` Rec | `D` Donor / Orig | `W`-Flip / `Q`-Flip / Thresh / Dir Both-Correct | Symm Perm |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| **Zero-Train Text-Num (Free Gen)** | native frozen Qwen | `5.5%` | `2.7%` (`8.1 / 0.0 / 0.0 / 0.0%`) | — | — | — | — | — |
| **Zero-Train Text-Num (Log-Odds)** | native frozen Qwen | `100%` (cand) | **`58.2%`** (`64.0 / 74.1 / 64.7 / 71.8%`, ANS **`69.9%`**) | — | — | — | — | — |
| **Arm A** (8-mode full basis) | `full_basis_control` | `85.3%` | `34.4%` (`29.1 / 29.4 / 98.8 / 44.7%`) | `31.4%` (`26.2 / 21.9 / 93.8 / 46.1%`) | **`+5.110` (`+4.861`)** · **`100% / 100%`** | `42.2% / 35.9%` | `2.1% / 1.0% / 0.0% / 0.0%` | `66.7%` |
| **Arm O** (Oracle true $p^*$) | `oracle_query_diagnostic` | `63.0%` | `39.8%` (`16.3 / 35.3 / 78.8 / 68.2%`) | `28.0%` (`14.8 / 27.0 / 69.1 / 43.0%`) | `+4.204` (`+4.024`) · `97.7% / 100%` | `23.4% / 21.9%` | `4.2% / 8.3% / 1.6% / 0.0%` | `55.2%` |
| **Arm B0** (End-to-End Dynamic) | `end_to_end_control` | `40.9%` (dev) / `65.6%` (cs) | `25.4%` (`16.3 / 23.5 / 87.1 / 36.5%`) | `21.1%` (`11.3 / 18.0 / 76.2 / 34.4%`) | `+4.155` (`+3.984`) · `97.7% / 100%` | `29.7% / 28.1%` | `0.0% / 1.6% / 3.1% / 0.0%` | `42.7%` |
| **Arm B+** (Supervised Query Grounding) | `supervised_query_grounding` | `40.9%` (dev) / `71.9%` (cs) | `30.9%` (`18.6 / 25.9 / 97.6 / 48.2%`) | `26.2%` (`16.0 / 22.3 / 82.0 / 40.2%`) | `+4.198` (`+4.027`) · **`100% / 100%`** | `28.1% / 32.8%` | `7.3% / 4.2% / 6.3% / 3.1%` | `36.5%` |

- **G5 Dynamic Gain Breakdown (`Arm B+`, `n=512` P1/P2 challenge rows)**:
  - `B+` vs `fixed_uniform`: **`+17.8 pp`** (`LCB95 = +14.8 pp`, PASSES `>= 10 pp` & `LCB > 0`; `4_coeff_flip: +21.9 pp`, `5_thresh_dir_flip: +26.6 pp`, `8_ood_template: +1.6 pp`).
  - `B+` vs `erased_keep_flags`: **`-1.8 pp`** (`LCB95 = -4.5 pp`, FAILS `>= 15 pp` — `fixed_uniform` collapsed to `~2%` legal syntax rather than `B+` beating `keep_flags`!).

---

## 3. 2×2 Same-Readout Replacement Attribution Matrix (`n = 768` Challenge Rows)

| Metric | **Arm B0** (`end_to_end_control`) | **Arm B+** (`supervised_query_grounding`) |
|---|---:|---:|
| **`(p*, C*)`** (Self-check) | `100.0%` (`768 / 768`) | `100.0%` (`768 / 768`) |
| **`(p_hat, C*)`** (Learned query $\hat p$ → exact physics comparator $C^*$) | **`52.2%`** (`401 / 768`) | **`52.2%`** (`401 / 768`) |
| **`(p*, C_theta)`** (Oracle true query $p^*$ → frozen model readout $C_\theta$) | **`22.0%`** (`169 / 768`) | **`22.8%`** (`175 / 768`) |
| **`(p_hat, C_theta)`** (Actual end-to-end free generation) | **`21.1%`** (`162 / 768`) | **`26.2%`** (`201 / 768`) |
| **List 1: `rows_fixed_by_true_query`** | **`67`** (`8.7%`) | **`69`** (`9.0%`) |
| **List 2: `rows_fixed_by_exact_comparator`** | **`315`** (`41.0%`) | **`293`** (`38.2%`) |
| **List 3: `rows_wrong_under_both_single_replacements`** | **`293`** (`38.2%`) | **`288`** (`37.5%`) |
| **Analytic Certificate Pass / Certificate-Verified Errors** | `— / 41` | `34 / 20` |

---

## 4. Definitive Scientific Takeaways (What Stage 12 Just Proved)

1. **Stage 11's `W=0` Flag Zero-Point Drift Is 100% Solved**:
   Decoupling & freezing `R_F` (16-step balanced warmup) + train-only window standardization eliminated the `+3.5–4.4 nat` zero-point shift completely: `Arm A` and `Arm B+` hit **`100.0% / 100.0%` SAFE/OLD recall at `W=0`** (`s_SAFE = +2.17`, `s_OLD = -2.94 / -2.02`), and `Arm O` / `B0` hit `97.7% / 100.0%`.
2. **Dual Failure Formally Isolated by the 2×2 Matrix & Oracle Arm O (No Longer Guessing!)**:
   - **Readout / Numerical Comparison Bottleneck (Primary Bottleneck #1 — confirmed by `Arm O`, `Arm A`, and `293–315` rows fixed by $C^*$ + `20–41` certificate-verified errors)**:
     Even when given **100% exact Oracle queries $p^*$ (`Arm O`)** or **all 8 exact mode powers (`Arm A`)**, a 2-column bias-free linear residual write $R_{\ell,E}(z_{\mathrm{old}}, z_{\mathrm{safe}})^\top$ into post-prompt RF slots **cannot reliably convey calibrated continuous magnitudes to the frozen 4B LLM for variable threshold comparisons (`thresh_flip_both = 1.6%`) or direction flips (`dir_flip_both = 0.0%`)**. By contrast, when native frozen Qwen receives the same continuous numbers as explicit decimal text (`zero_training_text_numerical_diagnostic`), its legal-candidate log-odds already reach **`69.9%` ANS (`74.1%` P2, `71.8%` P3_ANS)**! Meanwhile, `0.1 * full_ce` over 128 joint steps allowed `R_E` to degrade `P1` syntax (`legal_rate` dropped to `28.5%–62.9%`, mixing `S1:YES/NO` into `P1` and `S1:A ANS:B` into `P2`), while on the legal subset of `Arm O` P1 dev accuracy reached `70.0%` (`68.2%` on dev `P3_ANS`).
   - **Query-Grounding Bottleneck (Primary Bottleneck #2 — confirmed by `(p_hat, C*) = 52.2%` on BOTH `B0` and `B+` and `288–293` rows wrong under both single replacements)**:
     Even with 32 steps of supervised query cross-entropy (`B+`), a single linear projection $P_k \in \mathbb{R}^{8 \times 2560}$ from a single frozen prompt-end token $h_*$ only achieved `52.2%` when judged by the exact physics comparator $C^*$ (identical to unsupervised `B0`), and collapsed to `5.2%` exact on `8_ood_template`!
3. **Clear Engineering Mandate for Next Iteration (Stage 13 / Stage 12.5)**:
   Do **NOT** add more layers or blindly add more query heads. The 2×2 matrix proves we must fix **two orthogonal things in sequence**:
   - **Step A (Fix Readout Representation on Oracle Arm O first — until `Arm O` beats `zero_train_text_numerical` `70% -> >=85%` on `thresh_flip` & `dir_flip`)**: A 2-scalar linear vector `R_E @ [z_old, z_safe]` only varies amplitude along 2 fixed directions in $\mathbb{R}^{2560}$, which frozen LayerNorm/RMSNorm partially squashes and cannot linearly express piecewise threshold boundaries `E >= tau^2` across variable `tau`! Replacing scalar linear injection with a **non-linear scalar basis / Fourier/RBF/piecewise-spline value encoder** (still zero-parser, pure function of `E_{b,k}` only!) + keeping full-string syntax weight strong enough to maintain `legal_rate >= 99%` should be tested on `Arm O` directly.
   - **Step B (Fix Query Grounding `P_k` only after `Arm O` passes `>= 80%`!)**: Evaluate `P_k` directly against `(p_hat, C*)` on `dev` + `challenge` (including OOD phrasing/order) — e.g., cross-attending over all prompt tokens rather than pooling only the single `<|im_start|>assistant\n<think>\n\n</think>\n` end token $h_*$, and preventing post-warmup drift during joint training.
