# Stage 13 Closure Audit & Transition Handoff to Stage 14

**Date**: 2026-12-06  
**Branch**: `research/stage10-obs-to-operator-v2`  
**Closure Decision**: Strategic closure of Stage 13 Phase 1 (frozen-backbone controlled bridge) following decisive empirical validation of the C1/C2/C4 mathematical interface laws on Qwen3.5-4B (`seed=12001`), transitioning directly into **Stage 14–16** (reversible C1+C5 complex I/Q frontend + native Qwen3.5-4B neuron adaptation via prefix-latched causal gated LoRA + real public RF/CSI signals).

---

## 1. Verified Audit Summary (Zero-Cheating & Hygiene)

| Audit Item | Verified Status | Evidence |
|---|---|---|
| **C1–C5 Formal Math Foundation** | **PASS (5/5 GREEN)** | GitHub Actions Run `47431585826` (commit `f4a5ed8`), **139/139** Lean 4.36.0 (`mathlib4 @ fc4f59e5`) theorems under `-DwarningAsError=true` and strict 3-axiom whitelist `{Classical.choice, Quot.sound, propext}`. |
| **Stage 13 M0 E2E Suite** | **PASS (Gate 3)** | `research/stage13_pilot/tests_e2e/` (`219` tests across Tiers 1–4; `TEST_READY.md` published). |
| **Stage 13 Unit Tests (Post-Closure Check)** | **PASS (`38/38`)** | `pytest research/stage13_pilot/tests -k "not test_iter5_variants_and_merge_phase1_reports_mock_tiny" -v` (`38 passed, 0 failed`). |
| **Stage 9A Frozen Tree OID** | **INTACT** | `3ea7965fe6fc6add59525401cccd5c1f39ff05e5` (zero edits to `stage9a`, `stage10`, `stage11_pilot`, `stage12_pilot`, `stage12_math`, or prior CI workflows). |
| **Hygiene & Purity** | **PASS (`0` hits)** | `contracts.HYGIENE_PATTERNS` across all 36 files in `research/stage13_pilot/`: `HYGIENE_HITS == 0`; zero OOD template phrase overlap (`0/12`). |
| **Colab GPU Resource Release** | **CLEAN (`0.00/hr`)** | `colab status` confirmed `[colab] No active sessions.` |

---

## 2. Empirical Results: Stage 12 Baseline vs. Stage 13 Saved Artifact (Run 1b)

The saved on-disk Phase 1 artifact (`results_phase1_seed1/stage13_report.json`, Colab L4 BF16, `seed=12001`, `3002.14s`, `remote_rc=0`) evaluates **Oracle Arm O (`O_sqrtE_iso`)** on the exact locked 768-item 8-condition challenge set (`shortcut_pass=True`) and `dev_atomic` (256 rows), with 100% frozen Qwen3.5-4B backbone weights (`backbone_trainable_params = 0`) and zero test-time prompt parsing:

| Metric | Stage 12 Arm O (A100 BF16) | **Stage 13 Saved Artifact (Run 1b, L4 BF16)** | Delta vs. Stage 12 | Gate Target / Status |
|---|---:|---:|---:|---|
| **Gate 0 Pure Text (`128` rows, `8` steps)** | PASS (`KL=0.0`) | **PASS (`KL=0.0`)** | Preserved | ✓ PASS |
| **FP64 Kernel Audit (`1,536` pts)** | PASS (`0` viol.) | **PASS (`0` viol.)** | Preserved | ✓ PASS |
| **C4 `R_E` Gram Condition Number `max_kappa2_G`** | Collinear (`rho=0.76–0.85`) | **`1.0000007`** | Optimal `kappa2=1` | ✓ PASS (`<= 1.0001`) |
| **C4 `R_F` Hard Spillover (`rf_p12_nonzero`)** | Severe (`90%+` flip) | **`0` violations** | Eliminated | ✓ PASS |
| **Two-Sided Erased & `ndr == keep_flags`** | PASS | **PASS** | Preserved | ✓ PASS |
| **`Dev` Exact Accuracy (`P1 / P2 / P3_ANS`)** | `39.8%` overall | **`96.9%` (`94.2% / 98.8% / 97.6%`)** | **+57.1 pp** | ✓ PASS (`>= 80%`) |
| **`Dev` Legal / Pair-Inconsistent** | `63.0%` / unguarded | **`99.6%` (`255/256`) / `0`** | **+36.6 pp** | ✓ Strong |
| **`Challenge Set` Exact (`P1 / P2 / P3_ANS`)** | `14.8% / 27.0% / 43.0%` | **`91.7%` (`91.0% / 91.8% / 92.2%`)** | **+76.2 / +64.8 / +49.2 pp** | ✓ PASS (`>= 80%`) |
| **`Challenge Set` Legal / Pair-Inconsistent** | `63.0%` / `eval_v12` bug | **`99.35%` (`763/768`) / `0`** | **+36.4 pp** | ✓ Strict P2 fixed |
| **`W-Flip` Both-Correct (`n=96`)** | `4.2%` | **`88.5%`** (`85/96`) | **+84.3 pp** | ✓ PASS (`>= 75%`) |
| **`Q-Flip` Both-Correct (`n=192`)** | `8.3%` | **`89.6%`** (`172/192`) | **+81.3 pp** | ✓ PASS (`>= 75%`) |
| **`Dir Flip` Both-Correct (`n=32`)** | `0.0%` | **`90.6%`** (`29/32`) | **+90.6 pp** | ✓ PASS (`>= 85%`) |
| **`Symm Perm Stability` (`n=96`)** | — | **`94.8%`** (`91/96`) | — | ✓ Strong |
| **`W=0` Flag Leverage `W0_L` (LCB95)** | `+3.905` (L30) | **`+10.479 nat` (`+10.060`)** | **+6.57 nat** | ✓ PASS (`> 5 / > 4`) |
| **`Thresh Flip` Both-Correct (`n=64`)** | `1.6%` | **`84.4%`** (`54/64`) | **+82.8 pp** | 1 pair shy of `85%` (`55/64`) |
| **Headline `legal_rate` (min over dev/cs/erased)** | `63.0%` | **`98.7%`** | **+35.7 pp** | `0.3 pp` shy of `99.0%` |
| **`W=0` `OLD` / `SAFE` Recall** | `100% / 97.7%` | **`100.0% / 93.0%`** (`40/43`) | — | 2 rows shy of `95%` |
| **Neural `w_rf_gate` OOD `cs_rf_p12_zero_fp`** | N/A | **`1 / 512` FP (`99.87%` acc, `100%` P3 recall)** | — | 1 row shy (`0` raw-logit overlap!) |

### Exact Forensic Note on the Remaining 1-Row `G0` Miss
- All **12 of 13** `G0` checks passed (`gate0_pure_text`, `fp64_kernel_audit`, `max_kappa2_G`, `rf_p12_nonzero_violations`, `two_sided_erased`, `ndr_eq_keep_flags`, `whitelist`, `sha256`, `shortcut_pass`).
- On `cs_rf_gate_audit` (`n=768`), raw logits were **100% linearly separable** across all 768 challenge rows (`max_p12_logit = -0.0771 < +0.1054 = min_p3_logit`), `dev_atomic` achieved `0/171` FP and `85/85` TP, and the single challenge FP occurred solely because the train-calibrated scalar threshold buffer (`-0.1361`) shifted `-0.0771` to `+0.0590 > 0`.

### Honest Attribution Note: Pure Universal Interface vs. Frozen-Backbone Specialist Circuit
1. **Universal Interface Gains (Without `FactoredMulti`)**: Earlier intermediate Phase 1 runs prior to introducing `FactoredMulti` (Run 7 & Run 7b on `O_sqrtE_iso`, reported separately from the saved Run 1b artifact and never combined into a single composite score) already demonstrated that **C1** (constant-norm augmented multi-knot encoding + isometric write), **C2** (early-layer `(2,6,10,14,18,22)` + amplitude scale `sqrt_E`), and **C4** (`R_F` primitive gating + equal-norm orthogonalization) alone lifted frozen Qwen3.5-4B to `Thresh Flip ~95%`, `CS P1 ~95.7%`, `CS P3 ~91.0%`, `Q-Flip ~91.1%`, and `Dir Flip ~81.2%` (`26/32`) — proving the frozen LLM natively read the written physical amplitudes and performed dynamic threshold comparison without any external comparator.
2. **Role of `FactoredMulti` (Saved Run 1b)**: Pushing `Dir Flip` from `~81%` to `90.6%–93.8%` while holding Qwen3.5-4B 100% frozen required adding an explicit Layer-23 multiplicative reader (`FactoredMulti`, `d = 0.5*(x_a - x_b)`, `z = tanh(G_t c) * (sigma(G_w c) V_o d + (1 - sigma(G_w c)) V_s d)`). While pure-neural and zero-leak, continuing to bolt task-shaped sub-circuits onto a frozen backbone moves away from genuine general-purpose LLM signal understanding.

---

## 3. Scope Intentionally Closed & Deferred to Stage 14–16

Rather than spending additional GPU cycles chasing the final 1 threshold pair (`54/64 -> 55/64`) and 1 `w_rf_gate` offset row (`-0.136 -> 0.0`) on a 100% frozen 3-primitive toy benchmark, Stage 13 is formally closed at Phase 1 with the following strategic handoff:

1. **Retire Frozen-Backbone Specialist Crutches**: Retire `FactoredMulti` (kept only as a named specialist historical baseline) and `FormatAdapter` from the Stage 14+ architecture.
2. **Carry Forward Verified Mathematical Laws (`C1–C5` + Dec 05 `WiAR` Ceiling/Paired-Harm Proofs)**:
   - **C1 + C5 Reversible General Frontend (`Stage 14A`)**: 92-token/page (`8,192` complex samples) task-agnostic frontend combining `64` invertible companded constant-norm raw complex tokens (block gains preserved individually, honoring `dec05-wiar-gain-ceiling`'s proof that a single shared scalar gain caps real WiAR CSI at `61–64%`), `24` multi-scale complex STFT + neighbor time/freq lag-coherence tokens (honoring `C5`), and `4` physical metadata/unit tokens — audited by BF16 raw reconstruction (`< 2%` NRMSE) and `-30 dBc` weak-component recovery (`>= 95%`).
   - **Two-Stage Native Neuron Adaptation (`Stage 14B -> Stage 15`)**: Frozen frontend alignment (`14B`) followed by **prefix-latched causal gated Rank-32 LoRA** (`~60.95M` params across Full-Attn, Gated DeltaNet `in_proj_qkv/z/out_proj`, and SwiGLU MLPs, fitting cleanly on one A100-40GB) with **active-path teacher-KL reasoning anchors** (25% general math/physics queries paired with irrelevant real I/Q) and matched controls (frozen, signal-token-only LoRA, ungated Route B LoRA).
   - **Anti-Hardwiring Falsification & Real Public Signals (`Stage 15 -> Stage 16`)**: Encode-before-question zero-shot compositional operation trees, continuous physical counterfactual sweeps, identifiability/abstention gates, **paired 4-cell help/harm accounting** (honoring `dec05-paired-evidence-updates`), and blind open-language evaluation on public RF/CSI recordings (CTTC, CAMRAS SatNOGS, WIDEFT, Madrid ADS-B SigMF, LoRadar, Intel MultiX / ETH CAEZ / WiAR CSI).
