# EM-FloatFormer Stage 10 — Independent Blind Adjudication & Final Three-Way Verdict

**Adjudication UTC**: `2026-12-03T00:06:55Z`  
**Stage 9A Immutability Guard**: `PASS` (`research/stage9a` tree OID = `3ea7965fe6fc6add59525401cccd5c1f39ff05e5`)  
**Emit Manifests Verified (SHA-256 + `LOCKFILE.json`)**: `csi` (`PASS`), `sdr` (`PASS`), `qwen` (`PASS`)  
**Blind Holdouts Unopened & Sealed**: `gate1_final_recheck_256`, `gate2_blind_512_batch1`, `gate2_causal_multi_query_128`, `gate2_blind_512_batch2_GRAY` (`gray_retest_batch2_unlocked = false`)

---

## Executive Three-Way Verdict Table (Independent Adjudications)

| Track / Falsifiable Question | Independent Verdict | Core Verified Evidence |
|---|---|---|
| **Formalization (`Lean 4.36.0`)** | **`LOCAL_PRECHECK_PASS` (CI-Ready)** | 7/7 public theorems compiled under `-DwarningAsError=true` with 0 warnings/errors; transitive `#print axioms` strictly within `{propext, Classical.choice, Quot.sound}` (0 `sorryAx`, 0 `ofReduceBool`). |
| **Verdict 1 · Safe Physical Update (Intel 5300 CSI)** | **`CONDITIONALLY PROVEN` ($K \ge 2$ Complex L2) / Honest Endpoint Divergence** | $K=1$ is strictly `UNIDENTIFIABLE` ($Q \equiv 0$, `7/26` negative transfer without external $B_E$; `0/26` under strict `safe_no_external_BE_flat`). For $K \in \{2,3,4\}$, U5 Theorem 3 certified shrinkage (`u5_safe_flat`, locked $\delta=0.25$) achieves **`0/26` complex L2 negative transfers** across all $K \ge 2$ and the entire $\delta \in \{0.10, 0.25, 0.50, 0.75\}$ grid (`1.1050 -> 0.9958` vs `flat_from_late`; `0.9950 -> 0.8744` vs `anchor_interp_from_late`), `0` Theorem 3 & 4 violations. Because Modes 2–3 lose phase coherence while keeping amplitude shape, complex fallback protects L2 but does not beat `old_weights` on magnitude-only 85K GPT sorting (`28/676` vs `168/676`). |
| **Verdict 2 · Real SDR Forward Gain (435 MHz OFDM / Pluto 850 MHz / CTTC X310)** | **`MIXED` (Strict Causal Protection & Controlled Gains; Honest Natural Negative/Inconclusive Exits)** | **OFDM 435 MHz**: lowest full-stream NLL (`0.2965` vs `0.3834` frozen / `0.5855` new-pilot), `11/11` (`100%`) burst abstention (`TTI 655–665`), rejected isolated `TTI 666`, relocked at `TTI 671`; **honest negative post-relock gain** on `TTI 672–741` vs `new_pilot_only` (`-0.0730 nat/bit`). Collinear $\pi$-jump audit confirms $Q=0$ blind spot (`0/50`) caught `50/50` (`100%`) by complex gain innovation. **Pluto 850 MHz**: strict causal lock fixes `91.61%` lookahead bug (`560/560` strictly causal, min margin `+221` samples, `100.0%` acc vs `40.71%` position prior). **CTTC X310**: causal sync recovers `9/9` bit alignments, `0/9` negative transfer (`u5_safe_gated` `90.96%` vs `frozen_old` `63.43%` `PASS`), natural arm vs `new_pilot_only` honestly **`INCONCLUSIVE`** (`+1.95 pp`, $G=9$), controlled `cfo_ramp_neg` **`+4.12 pp`** over `new_pilot_only` and `+2.11 pp` over `ungated_phase_track` (with explicit DFT ICI caveat). |
| **Verdict 3 · Frozen `Qwen/Qwen3.5-4B` Single-Layer Dynamic Gate Operator** | **`GATE0_PASS` · `KERNEL_PASS` · `GATE1_STOP` (Refuted)** | Pure-text invariance is bit-exact (`128/128`, `KL == 0.000000 nat`, `max_abs_logit_diff == 0.0`). Live internal diagonal operator $W q_t$ matches independent reference kernel (`512/512` rows, `max_rel_err = 3.30e-8`). On blind Gate 1 (`N=256`), **`S3 = 24/256 (9.38%, LCB 4.84%)` fails all 3 formal tests** and ties **`A5_swapped = 25/256 (9.77%, diff -0.39 pp, McNemar p = 0.7095)`**, while honest rule baseline **`A3 = 256/256 (100.00%)`**. Gate 2 (`N=512`) and Gate 3 (`9B/27B`) are **strictly NOT unlocked**. |

---

## Detailed Blind Gate 1 Adjudication (`Qwen/Qwen3.5-4B` BF16, Layer 14, 43,136 Params)

### Pre-Unblinding Audits (Zero Gray Zone)
- **Parameter Whitelist (`param_whitelist.json`)**: `PASS` — `43,136` trainable parameters (`bridge.P`: `[16, 2560]`, `bridge.M_alpha`: `[32, 34]`, `bridge.M_beta`: `[32, 34]`) on median Gated-DeltaNet layer `14` of `32`; **`0` trainable parameters** across all `4,205,751,296` frozen backbone weights (`embed_tokens`, `in_proj_qkv`, `in_proj_z`, `lm_head`, and all other 31 layers).
- **Gate 0 (`gate0_report.json`)**: **`PASS`** — `128/128` pure-text prompts (`112` cache resets, `16` multi-turn continuations, `3,568` prefill positions, `1,920` decode steps): `prefill_logits_bitwise_equal = true`, `decode_logits_bitwise_equal = true`, `tokens_exact_equal = true`, `max_abs_logit_diff = 0.0`, `max_kl_nat = 0.000000`, `mean_kl_nat = 0.000000`. Conditional slotted KL (matched vs erased/gates-off, `N=128`): `mean = 0.1287 nat`, `p50 = 0.1182`, `p95 = 0.2547`, `max = 0.3320`.
- **Internal Numerical Kernel Audit (`kernel_audit.jsonl`)**: **`PASS`** — `512/512` audited dynamic-read records (`512` distinct non-zero $q_t$ vectors, `512/512` `packet_hex` matching sealed `gate1_blind_256.jsonl`), verified against `contracts.apply_diagonal_operator`: `max_abs_err_fp64 = 1.281e-6`, `max_rel_err_fp64 = 3.300e-8`, `gate34_flags_max_err = 7.129e-9`, `0` failures.

### Official Gate 1 Statistical Tests (`gate1_blind_256.jsonl`, $N=256$, $\alpha=0.005$, Bonferroni $M=3 \Rightarrow \alpha_{\mathrm{adj}} = 0.0016667$)

| Formal Gate 1 Test | Criterion | Observed Result | Exact Bound / p-Value | 20k Paired Bootstrap 95% CI | Outcome |
|---|---|---|---:|---:|---|
| **Test 1: `S3` Exact Accuracy** | $\ge 80\%$ & LCB $> 70\%$ | `24/256 (9.38%)` | Clopper-Pearson LCB = `4.84%`, $p = 1.0$ | — | **`FAIL`** |
| **Test 2: `S3` vs `A5_erased`** | $\ge +20$ pp & McNemar | `+8.98 pp` (`n10=23, n01=0`) | McNemar $p = 1.192\times 10^{-7}$, Mult. LCB = `+4.53 pp` | `[+5.86, +12.50]` pp | **`FAIL`** |
| **Test 3: `S3` vs `A5_swapped`** | $\ge +20$ pp & McNemar | `-0.39 pp` (`n10=6, n01=7`) | McNemar $p = 0.7095$, Mult. LCB = `-5.62 pp` | `[-3.12, +2.34]` pp | **`FAIL`** |

- **`A5_erased_keep_flags` leakage audit**: `1/256 (0.39%)` (`flag_leakage_warning = false`, zero flag leakage).
- **`A5_erased` vs `S3_both_gates_off`**: bitwise identical outputs on `256/256` examples (confirming exact zero-input linearity of bias-free `M_alpha`, `M_beta`).
- **`A5_swapped` counterfactual donor truth**: `19/256 (7.42%)` exact full-trace (`28.91%` ANS), confirming `S3` outputs do **not** track the swapped packet's physical channel either.

### All 13 Paired Arms on Sealed `gate1_blind_256.jsonl` ($N = 256$)

| Arm | Full Exact (`N=256`) | Uncond. `S1` | Uncond. `ANS` | Format Fail | `P1` (`n=86`) | `P2` (`n=85`) | `P3` (`n=85`) | `S3 - Arm` | McNemar $p_1$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `S3` | 24/256 (9.38%) | 17.97% | 25.78% | 24.61% | 4.65% | 10.59% | 12.94% | — | — |
| `A5_swapped` | 25/256 (9.77%) | 17.19% | 26.95% | 20.70% | 6.98% | 8.24% | 14.12% | -0.39 pp | 0.7095 |
| `A5_erased` | 1/256 (0.39%) | 8.20% | 0.39% | 70.31% | 0.00% | 0.00% | 1.18% | +8.98 pp | 1.192e-07 |
| `A5_erased_keep_flags` | 1/256 (0.39%) | 10.94% | 1.17% | 62.89% | 0.00% | 0.00% | 1.18% | +8.98 pp | 1.192e-07 |
| `S0` | 0/256 (0.00%) | 0.00% | 0.78% | 93.75% | 0.00% | 0.00% | 0.00% | +9.38 pp | 5.96e-08 |
| `S2` | 92/256 (35.94%) | 47.27% | 47.27% | 0.00% | 36.05% | 44.71% | 27.06% | -26.56 pp | 1 |
| `A3` | 256/256 (100.00%) | 100.00% | 100.00% | 0.00% | 100.00% | 100.00% | 100.00% | -90.62 pp | 1 |
| `S3_beta_only` | 7/256 (2.73%) | 13.28% | 14.06% | 33.59% | 1.16% | 0.00% | 7.06% | +6.64 pp | 7.629e-06 |
| `S3_fixed_qt` | 6/256 (2.34%) | 13.67% | 13.67% | 27.73% | 0.00% | 0.00% | 7.06% | +7.03 pp | 3.815e-06 |
| `S3_alpha_only` | 3/256 (1.17%) | 11.33% | 3.91% | 54.30% | 0.00% | 0.00% | 3.53% | +8.20 pp | 4.768e-07 |
| `S3_no_dynamic_read` | 1/256 (0.39%) | 8.98% | 0.78% | 68.75% | 0.00% | 0.00% | 1.18% | +8.98 pp | 1.192e-07 |
| `S3_static_prefix_only` | 1/256 (0.39%) | 8.59% | 0.78% | 68.75% | 0.00% | 0.00% | 1.18% | +8.98 pp | 1.192e-07 |
| `S3_both_gates_off` | 1/256 (0.39%) | 8.20% | 0.39% | 70.31% | 0.00% | 0.00% | 1.18% | +8.98 pp | 1.192e-07 |

### First-Principles Mechanistic Diagnosis (Linked to `dev_leverage_dissection.json`, Dev-Only)
1. **Format Steering Without Physical Information Transfer**: Zeroing all 34 bytes (`A5_erased` / `S3_both_gates_off`) leaves the frozen model at `70.31%` format failures (`S0`: `93.75%`). Injecting *any* non-zero packet (`S3` or `A5_swapped`) reduces format failures to `24.61%` / `20.70%`, explaining the `+8.98 pp` gap over `A5_erased` — while `S3 - A5_swapped = -0.39 pp` ($p=0.7095$) proves **zero record-specific physical decoding**.
2. **Single-Layer Bounded Gate Logit-Leverage Wall**: On blind `P3` (`n=85`), `S3` emitted **`SAFE = 58, OLD = 0`** across all 58 format-valid outputs (never once flipping to `OLD`). Independent dev-only dissection (`research/stage10/qwen/dev_leverage_dissection.json`) explains why: because `Qwen3_5GatedDeltaNet` applies frozen `RMSNormGated(core, z_t)` and frozen `out_proj` at 1 of 32 residual layers, modulating only bounded scalar gates $\alpha_t, \beta_t \in (0, 1)$ shifts the frozen LM-head `SAFE`-vs-`OLD` logit by at most **`~0.23 nat`** even on an exact 1-bit linearly separable flag (`|M_flag|` up to `27.35`), which is **10$\times$ smaller** than the frozen model's **`+2.27 nat`** `SAFE` language prior.
3. **Benchmark Soundness Confirmed**: Honest rule-based `A3` (consuming only raw unseen English prompts + the same 34-byte packet, zero AST) achieves **`256/256 (100.00%)`** across all three primitives (`P1/P2/P3`), proving the negative result reflects the single-layer frozen-backbone bounded-gate architecture rather than benchmark ambiguity or quantization defects.

---

## Verdict Artifacts in This Directory
- [STAGE10_VERDICT.json](STAGE10_VERDICT.json): machine-readable final three-way verdict across Formal, CSI, SDR, and Qwen.
- [qwen_gate1_adjudication.json](qwen_gate1_adjudication.json): complete Gate 0, kernel audit, whitelist audit, and 13-arm blind Gate 1 statistical report.
- [verdict_manifest.json](verdict_manifest.json): SHA-256 digests of all verdict artifacts and verified worker emit manifests.
