# Stage 8 Empirical Execution Report (Gate 1: `Stage 8A` + Gate 2: `Stage 8B` `4B` Hard-Stop Audit)

- **Governing Theory & Pre-Registration**: `research/stage8_math_optimal/` (`e2a7a4227a2ec264142f2d0765bf44b5362e6f91`, `117` Lean 4.36.0 root theorems, `0` warnings, `0` `sorry`, `0` falsifier counterexamples)
- **Stage 7 Empirical Baseline**: `research/stage7_feedback_weighting/` (`6ef86177fa156c378986ccde52ee5b395cc7c696`)
- **Statistical Discipline**: Zero post-hoc threshold editing; strict three-way verdicts (`PASS / FAIL / INCONCLUSIVE`); exact Clopper-Pearson, bounded/clamped Empirical Bernstein (`L_test = 128, alpha_test = 0.03`), exact cluster sign-flip permutation (`Holm-Bonferroni FWER = 0.05`), and paired Student-$t$ with Bonferroni `L = 12` (`99.58%` CI).

---

## 1. Gate 1 (`Stage 8A`: `$0` GPU, Pure CPU + All 3 Real Hardware SDR Corpora) — `100.00% PASS`

**Grand Summary**: **`110 / 110` primary gates `PASS`**, **`0 FAIL`**, **`0 INCONCLUSIVE`**, **`14 / 14` negative controls `100%` triggered**, total single-thread CPU wall time **`173.15s`** (`< 3 min`), **`$0.00` GPU**.

| Module | Real SDR Corpora (SHA-256 Verified) | Primary Gates | Negative Controls | Wall / Peak RAM | Verdict |
|---|---|---:|---:|---:|---|
| **8A-1 (`M8 + T5–T8`)** | `OFDM_435`, `PLUTO_850`, `CTTC_X310` (9 sessions) | `78 / 78 PASS` | `5 / 5` (`100%`) | `77.1s` / `1,965 MB` | **PASS** |
| **8A-2 (`M9 + M5 + T3/T4/T9/T13/T18`)** | `OFDM_435`, `PLUTO_850`, `CTTC_X310` (9 sessions) | `16 / 16 PASS` | `6 / 6` (`100%`) | `74.8s` / `1,965 MB` | **PASS** |
| **8A-3 (`M6 + M7`)** | `OFDM_435` (`742` OTA TTIs) | `16 / 16 PASS` | `3 / 3` (`100%`) | `21.3s` / `474 MB` | **PASS** |
| **Gate 1 Total** | **All 3 Hardware SDR Corpora** | **`110 / 110 PASS`** | **`14 / 14 (100%)`** | **`173.2s` / `< 2.0 GB`** | **GATE 1 UNLOCKED** |

### Headline Real-Hardware Validations
1. **T7 Hidden Reference Provenance on Real ADALM-Pluto 850 MHz + CTTC X310 Noise (`8A-1c`)**:
   - Covariance-only negative control sits at chance (`AUC = 0.5186 ∈ [0.47, 0.53]`).
   - Blind 4th mixed cumulant (`-2 rho sigma_s^4`, M8 Thm 5) shatters Gaussian confounding on real hardware at **`AUC = 0.9583 [0.9540, 0.9631]`** (`-1.8993` vs `-1.1424`, **`16/0/0`** exact 65,536-state sign-flip `p_Holm = 0.00022`); exact QPSK LLR hits **`AUC = 1.0000`**.
   - Multi-band `CTTC_X310` (`G=72`): Bayes mixture strictly beats naive-fresh **`72/0/0`** on `H_dup (+0.1954)`, `H_stale (+0.2091)`, `H_mis (+0.7482)` and confirms `H_mis > H_dup` **`72/0/0`** (`p_Holm = 0.00022`).
2. **Alternating-Sign Dichotomy & Real Pluto Barker-13 Sync (`8A-1b`)**:
   - Accessible-edge binary search (`N=64, W=9`) avoids blowup (`K(0.98)/K(0.50) = 0.263 <= 1.25`) vs full-circle `W=N=16` slope **`-1.9818`**; on real `PLUTO_850` Barker-13 (`2,240` frames, `G=16`), achieves **`99.955% / 99.866%`** lock with **`7.70x` speedup** (`16/0/0`, `p_Holm = 6.1e-5`).
3. **1-Bit Nonlinear Sign-Cache & 3-Region Aging (`8A-1a`)**:
   - Empirical log-log slope **`1.4957 [1.4850, 1.5066]`** matching theoretical $\Omega(s^{3/2})$ (`1.500`), strictly beating linear fusion at `s=0.01`; causal 3-region policy beats both rigid archival and rigid address on `OFDM_435` (`p_Holm <= 0.00665`) and `PLUTO_850` (`p_Holm <= 0.00665`).
4. **7-Param Confound Disambiguation & 3-Tier Real Cross-Device GLS (`8A-2a, 8A-2b`)**:
   - QPSK `K=4` nonlinear curve residual **`1.33e-15`** (noisy neg-control pinned at `0.500`) vs `K=5` / `pi/4`-diverse `K=4` hitting exact factor-`4` `N_cal = 11` (`0.0482` vs `0.0486` TOST PASS); on real `CTTC_X310` (`G=72`) & `PLUTO_850` (`G=16`), cuts 7-param RMSE by **`97.70%`** (`98.53%` on Pluto, `99.16%` on `f708_snr10`).
   - Moments-only soft-thresholding (`eta = 0.1875`) achieves strictly positive transfer (`+0.386..+0.602`) across Gaussian, skewed 2-point, and Student-`t(df=2.5, 4)` while undamped `eta=1` (`-2.00`) and James-Stein open-cone controls fail.
   - Real cross-device transfer (`CTTC 6 sessions -> PLUTO_850` with 10.9% AD9363 DC offset): Tier 1 (`-2.153`) and Tier 2 (`-1.044`) collapse, while **Woodbury Tier 3 GLS (`+0.00429`, `16/0/0` exact sign-flip `p_raw = 1.53e-5`)** transfers strictly positively.
5. **Covariance-Orthogonal Surgical Revision & Real Burst Conflict Anti-Collapse (`8A-2c`)**:
   - On correlated CTTC 6D prior (`|rho| = 0.8816`), `C_new Sigma_0 q = 0` achieves **`1.53e-16` mean drift** (`4.02e-18` var drift) vs Euclidean-orthogonal `> 5%` collateral damage.
   - On real `OFDM_435` sync-loss burst `TTIs 655–665`, closed-world softmax collapses (`w = 0.9924`, `Bit NLL = 2.7289`), while Huber-Chernoff diffuse conflict (`m=0`) detects burst at **`AUROC = 0.99663`** (`AUROC = 1.0000` on `CTTC f708_snr10` 26% spur) and slashes burst Bit NLL by **`-74.60%`** (`2.7289 -> 0.6931`, `p_Holm = 0.00684`).
6. **Zero-Sqrt BSS Replay & Deep Binary-Modular Quantized ReLU (`8A-3a, 8A-3b, 8A-3c`)**:
   - All `21/21` BSS designs satisfy `L <= L_opt` (`1.08x–1.16x rK` at `K=16`, up to `10.45x` smaller than `r^2 K` on real OFDM); on real `OFDM_435` (`G=12`), **all 4 `(r,K)` win `12/0/0` blocks** (`p_Holm = 0.001953`), cutting active-query NMSE **`34%–72%`**.
   - Deep binary-modular quantized ReLU logs **`0 / 1,000,000` `u_0` violations**, **`0 / 262,144` bit-index errors**, **`14` vs `254` ReLUs** at `eps=1e-8` and **`22` vs `2,046` (`93.0x`)** at `k=10` (vs fixed-point repeated-squaring overflow `4/4` triggered). Uniform-prior Carleman 2-cue witness (`M7.5`) passes `6/6` cells (`3/3` bump-only impossibility triggered).

---

## 2. Gate 2 (`Stage 8B`: Live NVIDIA L4 `Qwen/Qwen3.5-4B BF16` Hard-Stop Audit)

Following our pre-registered `4B -> 9B -> 27B` hard-stop ladder, `Qwen/Qwen3.5-4B (BF16)` executed on a single NVIDIA L4 (`22.03 GiB` VRAM). **Both positive discoveries and honest pre-registered hard-stop triggers are reported verbatim below** (L4 session stopped immediately after `4B` at `0.00 CU/hr`, saving `9B/27B` CU until `8B-2` shortcut gating is redesigned!).

### 2.1 Stage 8B-0 (Live `4B` Taps on Exact Stage 7 `2,048`-Packet Panel `SHA: d92d29e50cc17d84`) — **Schur/BLUE Fusion Confirmed**
- **Exact Analytical Audits**: 5-term late-layer telescoping verified (`abs_err = 1.11e-16`); exact 1D Schur SNR increment identity verified (`abs_err = 0.0`: `L8_soft -> L16_soft` `+0.0174 SNR`, `L8_soft -> L24_prose` `+0.0230 SNR`); whitened early spectrum `L8_last_soft` `fisher_snr_trace = 1,690.5`, `erank = 14.08` (out of 15 max directions).
- **Zero-GPU Multi-Tap Schur/BLUE Fusion (`S2`, `0.000 nat` NL drift)**:
  - `L8_last_soft` baseline: `test_state_nll = 0.9476` (`68.75%`), `stage6_menu_nll = 0.3063`.
  - **`F3_L8_both_L16_L24_soft`**: `test_state_nll = 0.7963` (**`+0.1513 nat`**, Bonf 99.58% `[+0.0460, +0.2567]`, `73.44%`), `stage6_menu_nll = 0.2639` (**`+0.0424 nat`**, 95% CI `[+0.0038, +0.0809]`).
  - **`F2_L8_soft_L24_prose`**: `stage6_menu_nll = 0.2639` (`87.70%`, **`+0.0424 nat`**, Bonf 99.58% **`[+0.0035, +0.0813]`**!).
- **8B-0 Auto-Skip Gate**: `temp_cal_L32_prose_acc = 59.77% < 75%` and `best_schur_menu_nll = 0.2639 > 0.162` -> `skip_8b2b = False` (unlocked `8B-2`).

### 2.2 Stage 8B-1 (`T11.2 + T10/T12/T20` Strict Host-Advantage on `1,280` Unseen Compositional Packets, `0` Host Backprop)
Panel `SHA-256 = 0dfb7b27ec2981d7...` (`1,024` atomic train / `512` dev / `1,280` unseen weight-2,3,4 compositional test, `0` task overlap, `peak_vram = 11.69 GiB`):

| T20 Fair-Attribution Arm | Unseen `8B-1A` NLL / Acc | In-Schema (`640`) | Out-of-Schema (`640`) | `8B-1B` Active `cos^2` | `8B-1B` Cond. Gain / Post-Read Acc |
|---|---:|---:|---:|---:|---:|
| `A1_direct_task_isolated` | `0.6931` / `49.14%` | `0.6931` / `49.69%` | `0.6931` / `48.59%` | `0.1094` | `0.1094` / `49.84%` |
| `A2_direct_shared_blind_text` | `0.7413` / `51.64%` | `0.7322` / `51.56%` | `0.7504` / `51.72%` | `0.1351` | `0.0901` / `56.72%` |
| `A3_fixed_schema_direct_shared` | `0.5163` / `66.72%` | `0.3381` / `84.38%` | `0.6944` / `49.06%` | `0.5000` | `0.3333` / `65.62%` |
| `A5_llm_host_erased_veto` | `0.7685` / `52.97%` | `0.7615` / `52.19%` | `0.7755` / `53.75%` | `0.1250` | `0.1250` / `49.84%` |
| `A5_llm_host_mismatched_veto` | `1.0268` / `50.63%` | `1.0435` / `51.56%` | `1.0100` / `49.69%` | `0.1250` | `0.1250` / `49.84%` |
| **`A6_llm_host_stage8_4b` (Frozen)** | **`0.5762` / `69.14%`** | `0.5912` / `68.13%` | **`0.5612` / `70.16%`** | **`0.8683`** | **`0.5789` / `79.45%`** |
| `A4_direct_shared_oracle_grammar` | `0.3085` / `86.25%` | `0.3381` / `84.38%` | `0.2788` / `88.13%` | `1.0000` | `0.6667` / `81.95%` |
| `A7_pure_physical_oracle` | `0.1679` / `93.67%` | `0.1736` / `93.91%` | `0.1621` / `93.44%` | `1.0000` | `0.6667` / `81.95%` |

- **What Passed Strongly**:
  - **`P3` Active Evidence-Read Routing (`PASS`)**: `A6_4B` achieves **`cos^2 = 0.8683`** (Bonf 99.58% `[0.8549, 0.8817]`, **`4.63x`** above T11.2's `0.1875` threshold) and `79.45%` post-read accuracy, beating `A1 (+0.4695)`, `A2 (+0.4888)`, and `A3 (0.5000)`.
  - **`V2` Oracle-Grammar Ceiling Integrity (`PASS`)**: `A6` sits cleanly below `A4` (`-0.2677 nat`).
  - **Every Directional Unseen-Compositional Contrast (`p < 1e-10`)**: `A6_4B` beats `A1` by **`+20.00 pp / +0.1170 nat`** (`[+0.0687, +0.1653]` Bonf), `A2` by **`+17.50 pp / +0.1651 nat`** (`[+0.1102, +0.2201]`), `A3` Out-of-Schema by **`+21.09 pp / +0.1333 nat`** (`[+0.0655, +0.2010]`), `A5_erased` by **`+0.1923 nat`** (`[+0.1235, +0.2611]`), and `A5_mismatched` by **`+0.4506 nat`** (`[+0.3527, +0.5485]`).
- **Why Pre-Registered Hard-Stop Triggered (`unlock_next_scale = False` on `4B`)**:
  - On `4B`, three pre-registered Bonferroni lower-bound *magnitude* cutoffs fell short by `0.015–0.08 nat` (`V1a bonf_lo = +0.1235` vs `0.15`, `P2a bonf_lo = +0.0655` vs `0.08`, `P1a bonf_lo = +0.0687` vs `0.15`), reflecting 4B's early-tap `L8` physical accuracy bottleneck (`~82%` compounded across weight-2,3,4 XOR parity) and smaller zero-shot multi-condition reasoning capacity vs `9B/27B`.

### 2.3 Stage 8B-2 (`4B` Pre-Cliff `L8 -> L24` `0.655 MB` BF16 Shortcut, `S0–S5`) — **Honest Hard-Stop Negative & Mechanistic Diagnosis**
- **Result (`overall_stage8b2_pass = False`, `peak_vram = 6.77 GiB`)**:
  - `S0_single_tap_baseline`: `s7_prose_state_acc = 53.91%` (`s7_stage6_menu_nll = 0.4763`), `frozen_nl_nll = 4.0793`.
  - `S2_multitap_schur_blue_zero_gpu`: `test_state_acc = 73.44%`, `stage6_menu_nll = 0.2639`, **`nl_drift = 0.0000 nat`**.
  - `S3_precliff (L8 -> L24, 327,681 BF16 params)`: `s7_prose_state_acc` **degraded** to `35.74%` (`menu_nll = 0.5661`), **`nl_drift = +2.0632 nat`** (`4.0793 -> 6.1425`, failing `<= 0.02 nat` guard!).
  - `S5_matched_param (L24 -> L24, zero L8 skip)`: **also degraded** to `38.87%` (`menu_nll = 0.5592`), **`nl_drift = +1.0313 nat`**!
  - `S4_postcliff (L8 -> L32)`: `50.98%` (`menu_nll = 0.4630`), `nl_drift = +0.1398 nat`.
- **Exact Mechanistic Root Cause**:
  1. Both `S3` (`L8 -> L24`) and `S5` (`L24 -> L24`) injected an **un-gated residual perturbation across all token positions** (including pure-NL sequences with zero soft waveform tokens!) directly into 8 frozen **Gated-DeltaNet** layers (`L24..L31`) with `lr = 2.5e-3` and alternating un-anchored Stage 8B-1 gradient steps — destabilizing the recurrent DeltaNet state updates and causing `+1.03` to `+2.06 nat` clean-NL drift.
  2. By contrast, **read-side multi-tap Schur/BLUE fusion (`S2`)** requires **zero host mutation**, guarantees **`0.000 nat` clean-NL drift by mathematical construction**, runs in `< 2 min` on CPU, and delivered **`+0.1513 nat` state / `+0.0424 nat` menu improvement**!
  3. **Actionable Engineering Blueprint for Stage 8B-v2**: Never inject un-gated residuals into frozen Gated-DeltaNet layers on clean-text tokens. Either (a) **gate the shortcut strictly on a soft-token indicator `m_EM ∈ {0, 1}`** (guaranteeing exact `0.000000 nat` NL drift on clean text by construction!) with KL-anchored small step size (`lr <= 2e-4`) and joint multi-task loss, OR (b) adopt **read-side Multi-Tap Schur/BLUE Fusion (`S2`)** + stronger `9B/27B` semantic hosts on `8B-1`!
