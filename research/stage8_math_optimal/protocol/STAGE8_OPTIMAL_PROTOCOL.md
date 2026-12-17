# EM-FloatFormer Stage 8 Optimal Pre-Registered Experimental Protocol

**Protocol ID**: `stage8-math-to-exp-optimal-v1.0`  
**Author**: `exp-architect` (Wave 2, EM-FloatFormer Stage 8 Math-to-Experiment Lab)  
**Status**: **LOCKED PRE-REGISTRATION (GATE 0 100% CLOSED)** — Built strictly on double-verified, Lean-4-kernel-proven Track A theorems (**`69` verified Lean 4.36.0 root theorems, `4,188` lines, `0 sorry`**, strictly `[propext, Classical.choice, Quot.sound]`): `M8MemoryTradeoff.lean` (`27` root theorems [`#58`]), `M6M7HostFrontier.lean` (`22` root theorems [`#63`]), and `M9M5FeedbackIdent.lean` (`20` root theorems [`#66`], v2.1 `12/12 PASS` [`#62`]).  
**Companion Machine-Readable Specs & Math Audit**:
- `stage8a_cpu_spec.json` (runnable `$0`-GPU CPU + Real-SDR validation specification)
- `stage8b_gpu_spec.json` (runnable surgical `google-colab-cli` GPU specification for `Qwen/Qwen3.5-4B`, `Qwen/Qwen3.5-9B`, `Qwen/Qwen3.8-27B`)
- `verify_protocol_math.py` $\to$ `protocol_math_audit.json` (machine-checked theoretical targets, non-asymptotic power-sized $N^*$, BF16 memory footprints, and Colab L4 CU budgets)

---

## 0. Executive Architecture & Mathematical Lineage

### 0.1 Why This Protocol Is Uniquely Mathematically Optimal

Stage 7 established three empirical anchors across `Qwen/Qwen3.5-4B (BF16)`, `Qwen/Qwen3.5-9B (Mixed-NF4)`, and `Qwen/Qwen3.8-27B (Mixed-NF4, bit-exact 2-bank L4, 1.36 CU)` on the locked `2,048`-packet panel (`SHA-256: d92d29e50cc17d84`):

| Stage 7 Anchor Metric (`512` Holdout Test) | `Qwen/Qwen3.5-4B` (`BF16`, 32L, $D=2560$) | `Qwen/Qwen3.5-9B` (`Mixed-NF4`, 32L, $D=4096$) | `Qwen/Qwen3.8-27B` (`Mixed-NF4`, 64L, $D=5120$) | Stage 8 Target Question |
| :--- | :---: | :---: | :---: | :--- |
| Selected Tap (`tier1_affine`, 0 host backprop) | `L8_last_prose`: `0.2246` / `89.26%` | `L8_last_prose`: `0.3058` / `86.13%` | **`L16_last_soft`: `0.2117` / `89.26%`** | Close `-0.0657 nat` DPI gap (8B-2) |
| Strongest Blind (`fixed_best_on_dev`) | `0.5445` / `66.41%` | `0.5576` / `65.82%` | `0.5394` / `67.77%` (`+0.3278 nat` gain) | Maintain/exceed on unseen tasks (8B-1) |
| Raw `pre_host_connector_16b` (`tier2_gelu96`) | `0.1459` / `93.36%` | `0.1459` / `93.36%` | `0.1459` / `93.36%` (`-0.0657 nat` vs 27B) | Beat isolated/schema direct controls (8B-1) |
| Final Layer `last_prose` (`tier1` / `tier2`) | `1.4264` / `60.55%` | `1.8644` / `44.14%` | **`7.1826` / `13.28%`** (MLP `21.29%`) | Rescue `L64_last_prose` via `L16 -> L48` (8B-2) |
| Controlled $m_0=4$ Alignment ($\cos^2\theta$) | `0.7930` | `0.6963` | **`0.8360`** ($4.46\times$ vs T11.2 $0.1875$) | Unseen-task evidence routing (8B-1B) |
| Verified L4 Footprint (`22.03 GiB` VRAM) | `9.26 GiB` / `6.6 min` | `11.65 GiB` / `9.5 min` | `17.97 GiB` / `28.7 min` (**`1.36 CU`**) | Full 3-scale Stage 8B $\le \mathbf{3.36\text{ CU}}$ |

Track A's formally verified theorems turn every Stage 7 empirical observation and open technical problem (`T3–T13`, `T18–T20`) into sharp, falsifiable experimental predictions with **zero free heuristics**:

| Stage 8 Module | Governing Track A Theorems & Lean 4 / Falsifier Status | Open Problems Closed | Hardware & Cost |
| :--- | :--- | :--- | :---: |
| **8A-1** (Memory, Leakage, Provenance) | `M8` Thms 1–5 (`M8MemoryTradeoff.lean`, **27 Lean 4 theorems `#58`**, `#54` PASS) | `M8`, `T5`, `T6`, `T7`, `T8` | Pure CPU + Real Pluto/CTTC/OFDM (**`$0` GPU**) |
| **8A-2** (Confounding, Transfer, Revision, M5) | `M9.1–M9.3`, `M5.1–M5.2` (`M9M5FeedbackIdent.lean`, **20 Lean 4 theorems `#66`**, `#62` 12/12 PASS) | `M9`, `M5`, `T3`, `T4`, `T9`, `T13`, `T18` | Pure CPU + Real CTTC/Pluto/OFDM (**`$0` GPU**) |
| **8A-3** (BSS Replay & Quantized ReLU) | `M6.1–M6.5`, `M7.1–M7.5` (`M6M7HostFrontier.lean`, **22 Lean 4 theorems `#63`**, `#51/#55` PASS) | `M6`, `M7`, `T8`, `T19` | Pure CPU + Real 435 MHz OFDM (**`$0` GPU**) |
| **8B-0** (Cached-Tap Diagnostic & Schur Fusion) | `T11.1(2)`, `T11.3(1–2)` (`M6M7HostFrontier.lean`, `#63`) | `T11`, `T19` | CPU on **existing Stage 7 `.pt` taps** (**`0.00 CU`**) |
| **8B-1** (Strict Host-Advantage Benchmark) | `T11.2(1a, 1b, 2, 3)` (`M6M7HostFrontier.lean`, `#63`, `#40/#41`) | `T10`, `T11`, `T12`, `T20` | Surgical Colab L4 `4B -> 9B -> 27B` ($\le 2.04\text{ CU}$) |
| **8B-2** (Pre-Cliff BF16 `L16 -> L48` Shortcut) | `T11.3(1–3)` (`M6M7HostFrontier.lean`, `#55`, `#63`) | `T11`, `T19` | Surgical Colab L4 Bank-1b `4B -> 9B -> 27B` ($\le 1.32\text{ CU}$) |

### 0.2 Three-Gate Zero-Wasted-GPU Waterfall

```
[GATE 0: Formal Closure — 100% VERIFIED CLEAN (69 Root Theorems, 4,188 Lines, 0 sorry)]
  - M8MemoryTradeoff.lean (27 thms VERIFIED #58)
  - M6M7HostFrontier.lean (22 thms VERIFIED #63)
  - M9M5FeedbackIdent.lean (20 thms VERIFIED #66)
        │
        ▼  (Stage 8A UNLOCKED immediately!)
[GATE 1: Stage 8A ($0 GPU — Pure CPU + Real Pluto/CTTC/OFDM, < 12 min CPU)]
  - 8A-1 (M8/T5-T8) + 8A-2 (M9/M5/T3,T4,T9,T13,T18) + 8A-3 (M6/M7)
  - Unlock rule: 0 FAIL and 0 INCONCLUSIVE on all primary gates; 100% negative controls trigger
        │
        ▼
[GATE 2a: Stage 8B-0 ($0 GPU / 0.00 CU — Cached Stage 7 .pt Taps Audit)]
  - 5-term telescoping + temp calibration + multi-tap Schur/BLUE fusion on 4B/9B/27B
  - If L64 collapse is pure logit-scale overconfidence -> skip shortcut training (save 1.32 CU!)
        │
        ▼
[GATE 2b: Stage 8B-1 & 8B-2 (Surgical Colab L4: 4B -> 9B -> 27B Hard-Stop Ladder)]
  - 4B runs first (0.22-0.47 CU): must pass T12 waveform-erasure veto & T11.2/T20 gates
  - ONLY on 4B PASS -> escalate to 9B (0.34-0.76 CU) -> ONLY on 9B PASS -> 27B (2-bank / Bank-1b)
  - Hard ceiling across ALL scales combined: <= 3.36 Colab Compute Units (CU)
```

---

## 1. Unified Statistical Contract, Power Sizing & Anti-Hacking Firewall

Stage 7's `E3` locked run produced `53 INCONCLUSIVE` cells despite `≤ 0.004` point error purely because `N_cal_est = 32,768` under Empirical Bernstein + `L_test = 256` yielded halfwidths `0.019 > δ = 0.015` (immediately hitting `212/212 PASS` at `4× N`). **Stage 8 eliminates underpowered `INCONCLUSIVE` results by construction** via pre-run non-asymptotic sample sizing (`verify_protocol_math.py`).

### 1.1 Family-Wise Error Control & Exact Finite-Sample Intervals

1. **Independent Sampling Unit**:
   - *Synthetic Monte Carlo (Stage 8A)*: Strictly independent draws from disjoint `SeedSequence([20260801, module_id, sub_id, arm_id])` streams.
   - *Real SDR Corpora (Stage 8A)*: Non-overlapping contiguous time clusters separated by hardware-audited guard bands (`G = 16` Pluto clusters of 140 frames; `G = 72` CTTC time clusters + `9` sessions; `G = 12` OFDM time blocks of 20 TTIs). Zero shared packets, zero lookahead, zero held-out probe leakage.
   - *LLM Tap & Query Panels (Stage 8B)*: Strictly independent packets grouped by capture/task batch with zero train/dev/test task overlap on unseen splits.
2. **FWER Budgets**:
   - **Stage 8A Synthetic Family**: $\alpha_{\mathrm{cal}} = 0.02$ across $L_{\mathrm{cal}} \le 64$ calibration intervals; $\alpha_{\mathrm{test}} = 0.03$ across $L_{\mathrm{test}} = 128$ primary test intervals (exact Bonferroni $\alpha_i = 0.03 / 128 = 2.34375 \times 10^{-4}$).
   - **Stage 8A Real-SDR Family**: Exact cluster-level paired sign-flip permutation test ($2^{16} = 65,536$ exact states on Pluto, min two-sided $p = 3.05 \times 10^{-5}$; $2^{12} = 4,096$ exact states on OFDM, min $p = 4.88 \times 10^{-4}$; `50,000`-draw cluster sign-flip on CTTC $G=72$ + exact $2^9 = 512$ session sign-flip) with **Holm–Bonferroni** step-down adjustment at $\alpha_{\mathrm{FWER}} = 0.05$, paired with cluster-block BCa bootstrap 95% CIs (`10,000` resamples).
   - **Stage 8B GPU Family**: Exact two-sided paired Student-$t$ CIs per packet (matching Stage 7 `paired_t_ci`), Bonferroni-adjusted across $L_{\mathrm{8B}} = 12$ primary contrasts per model scale ($\alpha_{\mathrm{adj}} = 0.05 / 12 = 4.167 \times 10^{-3}$; report both nominal 95% CI for Stage 7 continuity and Bonferroni 99.58% CI for hard gates!).
3. **Distribution-Free Interval Estimators (Zero Invalid Unbounded Bernstein)**:
   - *Binary rates (error, flip, accuracy)*: Exact two-sided **Clopper–Pearson** (`scipy.stats.beta.ppf`) and exact discordant-pair difference CI (`paired_binary_diff_ci`).
   - *Bounded continuous metrics* (loss in $[0, 1]$, clamped MSE): **Empirical Bernstein** with halfwidth $\sqrt{\frac{2\hat{v}\ln(4L/\alpha)}{N}} + \frac{7 R \ln(4L/\alpha)}{3(N-1)}$.
   - *Unbounded Gaussian / heavy-tail metrics* (unbounded quadratic MSE, 4th mixed cumulant, NLL differences): Either (a) explicit symmetric clamp $\pm C_{\mathrm{clamp}}$ with **certified analytical tail bound** added to the interval (generalizing Stage 7 E2's $\pm 36$ clamp + $\sqrt{12\Phi(-6)}$), OR (b) paired Student-$t$ / cluster permutation on real finite-sample corpora. Raw unbounded values are **NEVER** passed directly to Empirical Bernstein.
4. **Pre-Computed Non-Asymptotic Power-Verified Sample Sizes (`protocol_math_audit.json`)**:

| Statistical Regime | Tolerance $\delta$ or Effect $\Delta$ | Bonferroni $L$ / $\alpha$ | Worst-Case Variance / Range | Target Halfwidth or Power | Exact Min $N$ | **Locked Stage 8 $N^*$** |
| :--- | :--- | :---: | :---: | :---: | ---: | ---: |
| 8A Binary TOST (error / AUC / hit rate) | $\delta = 0.015$ | $L = 128$, $\alpha = 0.03$ | $v_{\max} = 0.25$, $R = 1$ | $\text{hw} \le 0.45\delta = 0.00675$ | `113,578` | **`131,072` ($2^{17}$)** |
| 8A Bounded Unit-Var Continuous TOST | $\delta = 0.020$ | $L = 128$, $\alpha = 0.03$ | $v_{\max} = 1.0$, $R = 4$ | $\text{hw} \le 0.45\delta = 0.00900$ | `260,434` | **`262,144` ($2^{18}$)** |
| 8B-1 Unseen Compositional Paired-$t$ | $\Delta = 0.08\text{ nat}$ | $L = 12$, $\alpha = 0.05$ | $\sigma_{\Delta} = 0.50\text{ nat}$ | Power $\ge 99.0\%$ | `1,056` | **`1,280` test pkts** |
| 8B-2 Late-Prose / Gap Paired-$t$ | $\Delta = 0.05\text{ nat}$ | $L = 12$, $\alpha = 0.05$ | $\sigma_{\Delta} = 0.35\text{ nat}$ | Power $\ge 99.0\%$ | `1,324` | **`512` (Stg7) + `1,280` (8B-1)** |

### 1.2 Three-Way Decision Rules & Anti-Hacking Firewall

- **TOST Equivalence** ($\delta$): `diff_CI ⊂ (-δ, +δ)` $\Rightarrow$ **`PASS`**; `diff_CI ∩ (-δ, +δ) = ∅` $\Rightarrow$ **`FAIL`**; straddling $\Rightarrow$ **`INCONCLUSIVE`**.
- **Directional Superiority** (margin $d_0$): `CI_lo > d_0` $\Rightarrow$ **`PASS`**; `CI_hi <= d_0` $\Rightarrow$ **`FAIL`**; straddling $\Rightarrow$ **`INCONCLUSIVE`**.
- **Upper-Budget / Converse Compliance** (ceiling $B + \delta$): `CI_hi <= B + δ` $\Rightarrow$ **`PASS`**; `CI_lo > B + δ` $\Rightarrow$ **`FAIL`**; straddling $\Rightarrow$ **`INCONCLUSIVE`**.
- **Protocol-Mismatch Veto (Non-Negotiable)**: Every module embeds at least one **active negative control** (e.g., Gaussian confounding line `AUC ≈ 0.50`, QPSK $K=4$ nonlinear curve `err ≈ 0.50`, Euclidean-orthogonal belief revision `drift > 0`, leaked-$\mathcal{H}_0$ BSS replay `bias > 0`, LLM waveform erasure `collapse to chance`). Failure of a negative control to trigger immediately vetoes the module regardless of headline metrics.
- **Anti-Hacking Lock**: Locked runs write atomic JSON with input-data SHA-256 + RNG seed manifests and are **never** overwritten, re-seeded, or re-toleranced. Any follow-up diagnostic uses disjoint fresh seeds (`20260900+`) and is tagged `post_hoc_diagnostic`.

---

## 2. Real-SDR Corpus Registry & Zero-Leakage Grounding (Read-Only)

All Stage 8A real-waveform experiments read **exclusively** from the three previously audited, SHA-256-verified public SDR corpora (never modifying the main `EM-FloatFormer` checkout; data loaded via read-only pipelines from the dedicated worktrees or official fetchers):

| Corpus ID | Hardware & RF Parameters | Pinned Read-Only Code & Manifest Source | Official Archive & SHA-256 Anchor | Audited Frozen Test Split & Clusters | Exploited Physical Features in Stage 8A |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`PLUTO_850`** | ADALM-PLUTO (AD9363), 850 MHz OTA QPSK, `7,096` frames × `7,560` samp (`126` sym × `20` SPS, `2` full period copies `2,520` samp) | `EM-FloatFormer-cli2-pluto\research\realdata_pluto_qpsk\` (`REPORT.md`, `prepare_benchmarks.py`, `tests_selftest.py`) | Mendeley DOI `10.17632/k72b4pnc5g.1`, `QPSKlink.mat` (`822,762,822` B), SHA-256 `c029532908f9702f...` | `train [200,3200)` \| guard `100` \| `dev [3500,4500)` \| guard `100` \| **`test [4800,7040)` (`2,240` frames, `G=16` clusters × 140, `224k` QPSK sym)** | Copy-1 vs Copy-2 independent thermal noise (`37.85 dB` SNR) for **8A-1c T7**; `t % 20 == 0` abrupt hardware jumps for **8A-1a**; Barker-13 alternating sidelobes for **8A-1b**; AD9363 DC offset for **8A-2b** |
| **`CTTC_X310`** | Ettus USRP X310, 3 bands (`433 / 708 / 2450 MHz`) × 3 SNRs (`0 / 10 / 20 dB`) = `9` indoor QPSK sessions (`2 MS/s`, `22M` samp/session, ~1s silent noise prefix) | `EM-FloatFormer-cli1-cttc\research\realdata_cttc_qpsk\` (`REPORT.md`, `data_manifest.json`, `adapter.py`) | Zenodo Record `4895133` (DOI `10.5281/zenodo.4895133`), `11/11` files MD5+SHA-256 verified (`sources.tar.gz`: `f9022be37d3eeadc...`) | `train 1,440` / `dev 864` / **`test 1,440` target pkts (`G=72` time clusters + `9` sessions, `331.2k` QPSK sym, $\ge 4,096$-sym guards)** | Real ~1s silent noise prefix for **8A-1c T7** correlated noise; 9 multi-band/multi-SNR sessions for **8A-2b 3-tier deconfounding**; `f708_snr10` `26% @ +1503 Hz` coherent spur & `f433` EVEN/ODD 1-bit shift for **8A-2a/2c** & **8B-1** |
| **`OFDM_435`** | 435 MHz pedestrian OTA SDR OFDM, `128`-FFT (`101` active sc, `14` QPSK pilots @ `sym=2`, `1,400` natural-binary 16-QAM REs), `742` TTIs (`5.1–30.4 dB` SINR) | `EM-FloatFormer-cli3-ofdm-stress\research\realdata_ofdm_stress_and_theory\` (`REPORT.md`, `ofdm_data.py`, `results/splits.json`) | `rikluost/sdr_ofdm_dataset_v1` @ `6f9821d6`, `ofdm_valset_4_8_sdr.pth` (`27,684,430` B), SHA-256 `e760079a888f37d8...` | `train [0,340)` \| guard `20` \| `dev [360,482)` \| guard `20` \| **`test [502,742)` (`240` TTIs, `G=12` blocks × 20, `1.344M` bits)** | Natural temporal autocorrelation decay (`lag 1..20`) for **8A-1a**; hardware sync-loss burst `TTIs 655–665` (`+11.58` samp slip `> CP=6`) for **8A-2c** anti-collapse; `101`-sc SVD channel basis for **8A-3a** BSS pool |

---

## 3. Stage 8A — `$0` GPU Pure-CPU & Real-SDR Validation Suite

**Execution Environment**: Local single-threaded CPU (`OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 TORCH_NUM_THREADS=1`, Python 3.12, NumPy/SciPy/PyTorch-CPU), peak RAM `< 2.5 GB`, total estimated wall-clock **`< 12 min`**, **`$0.00` GPU**.

---

### Module 8A-1: Memory Bit-Split, Alternating-Sign Localization & Hidden Provenance (`M8 + T5/T6/T7/T8`)

**Governing Lean-Verified Theorems (`M8MemoryTradeoff.lean`, `#58`)**: `cvar_kernel_energy_avg_bound`, `k_min_cvar_lower`, `charge_one_tv_hybrid`, `multi_active_markov_survival`, `full_circle_alternating_kl_lower`, `gaussian_waterfilling_regime1_opt`, `gaussian_waterfilling_regime2_opt`, `three_region_phase_diagram_exact`, `blind_fusion_strictly_worse_than_wz`, `binary_blind_fusion_llr_cutoff`, `binary_wz_strictly_between_twosided_and_ra`, `t7_confounding_line_iff`, `t7_confounding_negative_weight_exists`, `t7_bhattacharyya_nonneg`, `t7_dup_nll_bounds`, `t7_mis_gt_dup_nll`, `t7_stale_nll_pos`, `t7_law_of_total_variance`, `bpsk_fourth_mixed_cumulant`.

#### 8A-1a · 3-Region Optimal `(b_addr*, b_cont*)`, Exact `rho_*` / `tau_life` Boundary & 4-Tier Hierarchy
- **Synthetic Continuous Gaussian / Complex-IQ Matrix** ($M = 10, \alpha = 0.5, c = 10 \implies b_{\min} = 15.0, c/\alpha = 20.0$; $N_{\mathrm{mc}} = 131,072$ blocks per point):
  - Sweep cache budget $b \in \{10, 14, 16, 18, 20, 24, 30\}$ across effective correlation $\rho_{\mathrm{eff}} \in \{0.80, 0.90, 0.95, 0.9682, 0.9715, 0.9858, 0.995, 1.00\}$ (real) and complex-IQ $\rho_{\mathrm{eff}}^{\mathbb{C}}$ around $\rho_*^{\mathbb{C}} = \mathbf{0.866025}$:
    - **Region A ($b \in \{10, 14\} \le 15$)**: Pure archival ($b_{\mathrm{addr}} = 0$) strictly beats hybrid live re-measurement even at $\rho_{\mathrm{eff}} = 1.0$ (`D_arch = 0.2500 < D_hyb = 0.5000` at $b=10$).
    - **Region B ($b \in \{16, 18\} \in (15, 20)$)**: Verify 100% of $b_{\mathrm{cont}} = b - c$ allocates to vanished transients ($b_t^* = b - c, b_p^* = 0$); empirical crossover matches exact **$\rho_*^{(\mathrm{I})}(16) = 0.985813$** and **$\rho_*^{(\mathrm{I})}(18) = 0.971535$**, with smooth $C^1$ join at $b = 20$.
    - **Region C ($b \in \{20, 24, 30\} \ge 20$)**: Crossover locks at exact **$\rho_*^{(\mathrm{II})} = 0.968246$** (real) and **$\rho_*^{\mathbb{C}} = 0.866025$** (complex IQ).
  - *Nonlinear 1-Bit Sign-Cache vs Linear Test-Channel Fusion ($\alpha = 1, r = 1$)*: Sweep $s = 1 - \rho_{\mathrm{eff}}^2 \in \{0.2, 0.1, 0.05, 0.02, 0.01, 0.005\}$ ($N_{\mathrm{mc}} = 262,144$). Verify `1-bit sign(X)` cache strictly beats linear test-channel $D_{\mathrm{fusion}} = (4 + (1-s)/s)^{-1}$ with empirical MMSE reduction slope `1.50 ± 0.08` ($\Omega(s^{3/2})$) vs linear `2.00 ± 0.05` ($O(s^2)$), while remaining strictly above full-vector Wyner–Ziv $D_{\mathrm{WZ}} = s/4$.
  - *Binary Model A 4-Tier Hierarchy & U-Shaped Global Leakage*: At $p = 0.15$ ($\rho = 0.70$, exact $q_*(0.15) = 0.010447$), verify strict ordering at $D = 0.080223$: $R_{\mathrm{2sided}} (0.2069) < R_{\mathrm{WZ}} < R_{\mathrm{RA}} (0.4581) < R_{\mathrm{arch}} (0.5970)$; verify homogeneous blind-cache Bayes LLR cutoff ($p_c = 0.12 \le p = 0.15 \implies \text{gain} = 0.0000$ across $\mu \in \{0.5, 2.0, 10.0\}$); verify non-monotonic **U-shaped $\rho_*(\eta_{\mathrm{leak}})$** over $\eta_{\mathrm{leak}} \in \{0, 0.05, 0.15, 0.30, 0.50, 0.80\}$ at $N = 64, b = 4 < \log_2 N$.
- **Real-SDR Validation (`OFDM_435` + `PLUTO_850`)**:
  - On `OFDM_435` (`240` test TTIs, `G=12` blocks), construct a $N = 64$ sliding memory buffer with transient (`TTIs 655–665` burst / fast-fading subcarriers) vs persistent channel modes ($\alpha \in \{0.25, 0.5, 0.75\}$) across real temporal lags $\Delta t \in \{1, 2, 5, 10, 15, 20\}$ TTIs (empirical $\hat{\rho}(\Delta t)$ decaying to $0$ by lag `15–20`). On `PLUTO_850` (`2,240` test frames, `G=16` clusters), contrast intra-batch steady lags (`t % 20 != 0`, high $\hat{\rho}$) against abrupt hardware jump lags (`t % 20 == 0`, low $\hat{\rho}$).
- **Pre-Registered Gates (8A-1a)**:
  1. Synthetic 3-region empirical crossover $|\hat{\rho}_* - \rho_*^{\mathrm{th}}| < 0.005$ TOST across all 3 regions; Region A archival win `CI_lo > 0.0` at $\rho_{\mathrm{eff}} = 1.0$.
  2. Sign-cache beats linear fusion at $s = 0.01$ with `CI_lo > 0.0` and log-log slope $\in [1.42, 1.58]$; binary LLR cutoff gain TOST within $\pm 0.002$ of `0.0000`.
  3. On `PLUTO_850` (`G=16`) & `OFDM_435` (`G=12`), the 3-region theoretical policy `(b_addr*, b_cont*)` beats rigid all-archival AND rigid all-address baselines across mixed lags (`p_Holm < 0.01`).

#### 8A-1b · Accessible-Edge vs Full-Circle Alternating-Sign Localization & CVaR Kernel Energy (`T8`)
- **Controlled Kernel Suite** ($\nu = 1.0, \delta = 0.05, N_{\mathrm{trials}} = 16,384$ per cell; $\eta_{\mathrm{leak}} \in \{0.50, 0.80, 0.90, 0.95, 0.98\}$):
  1. *Same-Sign Sidelobes* ($N = 64, W = 9$ [deliberately non-divisible $W \nmid N$!]): Verify stride-$W$ successive halving (`multi_active_markov_survival`) achieves failure rate $\le 0.05$ (`CI_hi <= 0.055`) with call count $K_{\mathrm{emp}}$ strictly above `k_min_cvar_lower` $\frac{\nu^2}{16\mathcal{Q}(g; 2^b, N)}$ and within a constant factor $O(1)$ across $b \in \{0, 2, 4, 6\}$.
  2. *Accessible-Edge Alternating-Sign* ($N = 64 \ge 2W, W = 9, g(d) = (-1)^d \eta_{\mathrm{leak}}$): Run (i) **Noisy Binary Search Tree-Walk** (locating exact $A$) and (ii) **Pilot-Bit Sign Calibration** ($m = 16$ pilot bits resolving $\operatorname{sign}(g(a^* - A))$). Verify empirical calls $K(\eta = 0.98) / K(\eta = 0.50) \le \mathbf{1.25}$ (completely refuting $(1-\eta)^{-2}$'s $625\times$ blowup!).
  3. *Supportless Full-Circle Alternating-Sign* ($W = N = 16$ even, $g(0)=1, g(d)=(-1)^d \eta_{\mathrm{leak}}$): Run optimal genie-aided ($V = (-1)^A X$) Bayes log-likelihood detector at $\eta_{\mathrm{leak}} \in \{0.50, 0.70, 0.80, 0.85, 0.90\}$. Verify required calls for error $\le 0.15$ obey `full_circle_alternating_kl_lower` $K \ge \frac{4\nu^2 W \Delta^2}{(1-\eta)^2}$ with log-log slope $\frac{d\ln K}{d\ln(1-\eta)} \in [-2.10, -1.90]$!
- **Real-SDR Tie-In (`PLUTO_850`)**: Apply stride-$W$ + accessible-edge tree-walk localization to real Pluto Barker-13 frame-sync correlation profiles (`test = 2,240` frames, genuine alternating-sign sidelobes $|g(d)| = 1/13$ + rectangular-windowed sidelobes) under additive noise calibrated to $\nu \in \{0.5, 1.0\}$.
- **Pre-Registered Gates (8A-1b)**:
  1. Accessible-edge ratio $K(0.98)/K(0.50) \le 1.25$ (`PASS`) while full-circle slope $\in [-2.10, -1.90]$ (`PASS`) and $K_{\mathrm{emp}} \ge K_{\mathrm{LB}}^{\mathrm{Lean}}$ (`100%` of cells).
  2. Non-divisible $W=9 \nmid 64$ same-sign halving failure rate `CI_hi <= 0.055`.
  3. Real Pluto Barker-13 localization attains `>= 99%` frame-lock within theoretical $O((1+\nu^2/\eta^2)\log W)$ call budget (`16/0/0` clusters beating unstrided linear scan, $p_{\mathrm{Holm}} < 0.001$).

#### 8A-1c · T7 Hidden Reference Provenance: Gaussian Confounding vs $L>r$ Subspace vs BPSK/QPSK 4th Mixed Cumulant Break
- **Synthetic Exact Fixture** ($\gamma = \sigma_s^2 / \sigma_n^2 = 2.0$, $\sigma_s^2 = 2.0, \sigma_n^2 = 1.0$, $N_{\mathrm{mc}} = 131,072$ blocks of $n_{\mathrm{sym}} = 64$ symbols/pair):
  - Provenance catalog: $\mathcal{H}_{\mathrm{dup}}(1, 0.99)$, $\mathcal{H}_{\mathrm{fresh}}(1, 0)$, $\mathcal{H}_{\mathrm{stale}}(0.6, 0)$, $\mathcal{H}_{\mathrm{mis}}(0, 0)$, plus **exact confounding-line points** (`t7_confounding_line_iff`, $\beta_s = \frac{2}{3}$ identically!):
    - $\mathcal{H}_{\mathrm{conf}} = (\rho = 0.60, \kappa = 0.80)$,
    - **Opposite-Sign Witness** $\mathcal{H}_{\mathrm{neg}} = (\rho = 0.55, \kappa = 0.90 \implies c_{2,\mathrm{opt}} = \mathbf{-0.1400} < 0$!).
  - **4 Contrastive Tests**:
    1. *Gaussian Signal at $L = r = 1$ (Negative Control)*: Optimal Bayes likelihood-ratio classifier between $\mathcal{H}_{\mathrm{fresh}}$ and $\mathcal{H}_{\mathrm{conf}}$ MUST stay at exact chance: $\mathrm{AUC} \in (0.485, 0.515)$ TOST ($\delta = 0.015$). Verify exact closed-form naive-fresh excess NLL penalties (`protocol_math_audit.json`):
       - Duplicate: $\Delta\mathrm{NLL}_{\mathrm{dup}} = \mathbf{0.1446} < \frac{1-\ln 2}{2} = 0.1534$ nats/DOF (bounded!),
       - Stale ($\rho=0.6$): $\Delta\mathrm{NLL}_{\mathrm{stale}} = \mathbf{0.2746}$ nats/DOF,
       - Mismatch: $\Delta\mathrm{NLL}_{\mathrm{mis}} = \mathbf{0.9446}$ nats/DOF (strictly $> \Delta\mathrm{NLL}_{\mathrm{dup}}$, linear unbounded in $\gamma$!).
       Verify calibrated Bayes mixture posterior obeys exact Law-of-Total-Variance (`t7_law_of_total_variance`) and beats naive-fresh on all non-fresh hypotheses.
    2. *Gaussian Signal at $L = 8, r = 1$ ($d_\perp = 14$)*: Retaining $P_r^\perp$ breaks confounding cleanly; empirical Bayes error lies strictly inside Lean-verified Bhattacharyya–Le Cam sandwich **`[0.00226, 0.04743]`** (`B_tot = 2.3553`).
    3. *Discrete BPSK & QPSK Non-Gaussian Break at $L = r = 1$*: On the **EXACT SAME confounding line** ($\gamma = 2, \rho = 0.6, \kappa = 0.8$):
       - Second-order covariance classifier stays pinned at chance ($\mathrm{AUC} \in (0.485, 0.515)$ — mandatory negative control!);
       - **4th Mixed Cumulant Estimator** (`bpsk_fourth_mixed_cumulant`) $\widehat{\operatorname{cum}}(O_1, O_1, O_1, O_2) = \widehat{\mathbb{E}}[O_1^3 O_2] - 3\widehat{\mathbb{E}}[O_1^2]\widehat{\mathbb{E}}[O_1 O_2]$ recovers **`-8.00` (BPSK fresh) vs `-4.80` (BPSK conf)** and **`-2.00` vs `-1.20` per QPSK I/Q axis** (invariant to $\kappa \in \{0, 0.4, 0.8\}$!), achieving `AUC > 0.95` at $n_{\mathrm{sym}} = 64$;
       - **Exact Discrete QPSK LLR** ($\mathrm{KL} = 0.7977$ nats/sym, $\mathrm{TV} = 0.3179$) achieves `AUC > 0.995`!
- **Real-SDR Validation on `PLUTO_850` & `CTTC_X310` (100% Real Waveforms)**:
  - Extract equalized `100`-symbol QPSK payload vectors from `PLUTO_850` (`test = 2,240` frames, `G = 16` clusters), pairing Copy 1 vs Copy 2 of the same frame (`H_fresh_real`, independent thermal noise `37.85 dB`), Copy 1 vs Copy 1 + controlled $\kappa = 0.95$ real `CTTC_X310` silent-prefix noise (`H_dup_real`), frame $t$ vs $t+\Delta$ partial-overlap (`H_stale_real`), mismatched frame $t'$ (`H_mis_real`), and **`H_conf_real`** (Pluto QPSK symbols with real `CTTC_X310` silent-prefix receiver noise correlated at $\hat{\kappa} = \hat{\gamma}(1-\hat{\rho})$ to match `H_fresh_real`'s second-order cross-covariance $\hat{\beta}_s$ identically!).
  - Repeat provenance NLL calibration across `CTTC_X310` `f2450_snr10`, `f433_snr10`, and `f708_snr10` (`1,440` test packets, `G = 72` clusters).
- **Pre-Registered Gates (8A-1c)**:
  1. Gaussian $L=r=1$ Bayes AUC TOST within $0.500 \pm 0.015$; synthetic NLL penalties match closed forms within TOST $\delta = 0.020$.
  2. On **BOTH** synthetic QPSK and real `PLUTO_850 + CTTC_X310` `H_fresh_real` vs `H_conf_real` at $L=r=1$: covariance-only classifier AUC $\in [0.47, 0.53]$ (confounded!), while **4th mixed cumulant (`-2 rho sigma_s^4`)** achieves `AUC >= 0.90` (`CI_lo > 0.85`, Pluto `16/0/0` cluster sign-flip $p = 3.05 \times 10^{-5}$!) and exact QPSK LLR achieves `AUC >= 0.97`.
  3. On real `PLUTO_850` & `CTTC_X310`, Bayes mixture posterior strictly beats naive-fresh NLL on `H_dup_real`, `H_stale_real`, and `H_mis_real` (`p_Holm < 0.001`), confirming $\Delta\mathrm{NLL}_{\mathrm{mis}} > \Delta\mathrm{NLL}_{\mathrm{dup}}$ empirically on real hardware.

---

### Module 8A-2: Confound Nullspace, Empirical Transfer Cone, Surgical Revision & M5 Floors (`M9 + M5 + T3/T4/T9/T13/T18`)

**Governing Lean-Verified Theorems (`M9M5FeedbackIdent.lean`, `#66`, 20 root theorems; `#62` `12/12 PASS`)**: `quadrature_iq_det_exact`, `symbol_cfo_two_window_collision_and_three_window_sep`, `bpsk_always_rank_deficient`, `qpsk_four_probe_rank_obstruction`, `qpsk_five_and_pi4_four_full_rank`, `qpsk_nonlinear_ambiguity_curve_exact`, `rank_one_k_probe_fisher_attainment`, `transfer_cone_minimax_exact`, `transfer_damped_dichotomy`, `high_prob_transfer_all_eta_bound`, `soft_threshold_moments_transfer_bound`, `ridge_eigen_transfer_identity`, `multi_mechanism_risk_decomposition`, `map_tv_margin_stability`, `binary_flip_llr_threshold`, `huber_chernoff_misspec_exponent`, `surgical_revision_iff_cov_orth`, `bhattacharyya_tv_lecam_sharpened`, `fold_collision_integer_and_jensen_kernel`, `fold_near_threshold_exact_kernel`.

#### 8A-2a · Exact All-Order Nonlinear QPSK $K=4$ Ambiguity Curve vs $K=5$ / $\pi/4$-Diverse $K=4$ Disambiguation & Rank-1 $k$-Probe Allocation (`M9.1`, `T3/T4`)
- **Synthetic 7-Parameter Nonlinear Complex Baseband Suite** ($\mathcal{O}_{\mathrm{nl},k}(\theta) = z_k(\theta) + \gamma\overline{z_k(\theta)}$, $\sigma = 0.5$, $N_{\mathrm{mc}} = 131,072$ trials per test):
  1. **Axis-Aligned QPSK $K = 4$ All-Order Ambiguity Curve (Negative Control)**: Invertible $4\times 4$ phase matrix $D = [\mathbf{1}, t, -\omega, s]$ with $\phi_{0,k} \in \{0, \pi/2\}$. Sweep $g \in \{-0.6, -0.4, 0, +0.4, +0.6\}$ along exact v2.1 curve $\gamma(g) = ig$, $\alpha_{\mathrm{agc}}(g) = \ln(\sqrt{1+g^2}/(1-g^2))$ (`0.248563` at $g=0.4$), $D\beta(g) = -c\arctan g$ (`0.380506` at $g=0.4$). Verify: (a) deterministic noiseless output residual $\max_k |\mathcal{O}_{\mathrm{nl},k}(\theta(g)) - e^{i\phi_{0,k}}| < 10^{-14}$; (b) noisy binary hypothesis test between $\theta(+0.4)$ and $\theta(-0.4)$ under $\mathcal{CN}(0, 2\sigma^2 I_4)$ stays pinned at exact chance `error ∈ (0.485, 0.515)` TOST even at $N_{\mathrm{cal}} = 1,000$!
  2. **$K = 5$ QPSK & $K = 4$ $\pi/4$-Diverse Disambiguation + Exact Factor-4 Sample Threshold**: Compare (i) `K=5` QPSK (`{(0,0,0), (0,0,\pi/2), (1,0,0), (2,0,0), (0,\Delta\omega,0)}`) and (ii) `K=4` $\pi/4$-diverse (`{(0,0,0), (1,0,\pi/2), (2,0,\pi/4), (0,\Delta\omega,0)}`). Verify full Jacobian rank `7`, AND verify exact v2.1 **factor-4 sample threshold** $N_{\mathrm{cal}} = \lceil \frac{4\sigma^2(\Phi^{-1}(1-\delta))^2}{\|\mathcal{O}_{\mathrm{nl}}(\theta_1) - \mathcal{O}_{\mathrm{nl}}(\theta_2)\|_2^2} \rceil$ (`N_cal = 11` at $\sigma=0.5, \|\Delta\mathcal{O}\|_2=0.5, \delta=0.05 \implies \text{exact err} = \mathbf{0.048627}$): empirical error at $N_{\mathrm{cal}}$ passes TOST $\delta = 0.005$ against exact $\Phi(-\frac{\sqrt{N_{\mathrm{cal}}}\|\Delta\mathcal{O}\|_2}{2\sigma})$ AND strictly fails $\le 0.05$ at $N_{\mathrm{cal}} - 1$!
  3. **Single-Pilot $(\Delta f \cdot T_{\mathrm{win}})^{-2}$ CRLB Blowup & Rank-1 $k$-Probe Attainment (`M9.1(5–6)`)**: Sweep $\Delta f \cdot T_{\mathrm{win}} \in \{0.2, 0.1, 0.05, 0.02, 0.01\}$; verify $\sigma_5$ log-log slope $\in [1.90, 2.10]$ (CRLB RMSE slope $\in [-2.10, -1.90]$). For singular $F \succeq 0$ ($\operatorname{rank} F = 5 < 7$) and $k \in \{1, 2, 4, 8\}$, verify repeating the single rank-1 unit probe $a_\star \propto (F + k I_7)^{-1} v_{\mathrm{new}}$ attains exact minimax MSE $v_{\mathrm{new}}^\top (F + k I_7)^{-1} v_{\mathrm{new}}$ (`rel_err < 0.015` TOST) and ties/beats sequential adaptive greedy designs.
- **Real-SDR Tie-In (`CTTC_X310` `f708_snr10_QPSK` & `PLUTO_850`)**: On real equalized QPSK pilot tuples from `CTTC_X310` (with controlled hardware IQ imbalance $\gamma = 0.3i$ + real carrier spur on `f708_snr10`), verify $K=4$ axis-aligned pilot subsets suffer collinearity collapse on $(\gamma_i, \omega_{\mathrm{cfo}}, \Delta\phi_{\mathrm{sym}})$ while $K=5$ QPSK and $K=4$ $\pi/4$-rotated pilots cut joint parameter RMSE by $> 70\%$ (`p_Holm < 0.001` across `G=72` clusters).
- **Pre-Registered Gates (8A-2a)**: All 3 synthetic assertions + CTTC real-SDR disambiguation pass with `0 FAIL` and negative-control $K=4$ QPSK curve pinned at `0.500 ± 0.015`.

#### 8A-2b · Moments-Only Soft-Threshold Empirical Transfer Cone & 3-Tier Packet/Device/Operator Deconfounding (`M9.2`, `T18`)
- **Synthetic Transfer-Cone & Shrinkage Dichotomy Suite** ($b = 0.5, V = 4.0 \implies$ undamped boundary $u_{\mathrm{undamped}} = b + \sqrt{b^2+V} = \mathbf{2.5616}$; $N_{\mathrm{mc}} = 262,144$ trials across **3 noise laws**: Gaussian $\mathcal{N}(0, V)$, skewed two-point $p = 0.05$, and heavy-tail Student-$t$ $\mathrm{df} = 2.5$ scaled to variance $V$):
  - Evaluate unseen task directions across 3 regimes: (i) outside cone $u = 0.4 \le b$ (no $\eta > 0$ wins worst-case), (ii) **damped-only band** $u_0 = 2.0 \in (b, u_{\mathrm{undamped}})$ with soft-threshold $t = 1.0, \eta_{\mathrm{opt}} = \frac{(u_0-b)(u_0-t)}{u_0^2+V} = \mathbf{0.1875}$, and (iii) undamped cone $u = 3.5 > u_{\mathrm{undamped}}$.
  - Verify at $u = u_0 = 2.0$: undamped $\eta = 1$ incurs catastrophic **negative transfer** (`gain = -2.00`), whereas moments-only soft-threshold $\hat{g}_{\eta,t}(S) = \eta\operatorname{sgn}(S)(|S|-t)_+$ achieves **strictly positive worst-case expected gain $\ge +0.28125$** (`CI_lo > +0.25`) across ALL 3 noise laws (zero sample splitting, zero Gaussian assumption)!
  - Verify v2.1 all-$\eta$ high-probability single-realization bound with `|1-\eta|u + b` across $\eta \in \{0.5, 1.0, 2.0, 4.0\}$ at $\alpha = 0.05$: empirical violation rate `CI_hi <= 0.055` everywhere.
- **Real-SDR 3-Tier GLS/Fisher Deconfounding Hierarchy (`CTTC_X310` 9 Sessions + `PLUTO_850`, `T18`)**:
  - Train calibration updates on `6` CTTC sessions (`f2450_snr{0,10,20}`, `f708_snr{0,10,20}`), holding out (a) **same-packet** (memorization check), (b) **unseen packets in same 6 sessions** (same-device transfer), (c) **unseen band `f433_snr{0,10,20}`** (cross-band/session transfer), and (d) **unseen hardware `PLUTO_850`** (cross-device physical-operator transfer — shared CFO/phase-transport operator!).
  - Compare 3 pre-registered update rules matching Theorem M9.2(3):
    - **Tier 1 (`raw_unprojected`)**: $W O_{\mathrm{pkt}} \ne 0$ — lowest same-packet error, degrades sharply on new packets (injecting $\tau_{\mathrm{pkt}}^2 \|O_{\mathrm{pkt}}^\top W^\top v_{\mathrm{new}}\|_2^2$).
    - **Tier 2 (`same_dev_proj`, $P_{\mathcal{U}_{\mathrm{pkt}}^\perp}$)**: Strictly beats Tier 1 on unseen same-session packets, loses or goes negative on cross-band `433 MHz` / `PLUTO_850` due to band/hardware spur & DC bias!
    - **Tier 3 (`cross_dev_proj + soft_thresh`, $P_{(\mathcal{U}_{\mathrm{pkt}}+\mathcal{U}_{\mathrm{dev}})^\perp}$ + $\hat{g}_{\eta,t}$)**: Strictly positive transfer gain (`CI_lo > 0`, `p_Holm < 0.01`) on **BOTH unseen CTTC `433 MHz` band AND unseen `PLUTO_850` hardware**, empirically confirming Loewner hierarchy $G_{\mathrm{raw}} \succeq G_{\mathrm{same\text{-}dev}} \succeq G_{\mathrm{cross\text{-}dev}}$!
- **Pre-Registered Gates (8A-2b)**: Soft-threshold worst-case gain `CI_lo > +0.25` across all 3 noise laws while undamped $\eta=1$ has `CI_hi < -1.80`; all-$\eta$ violation `<= 0.055`; Tier 3 strictly beats Tier 1 & Tier 2 on cross-device transfer (`PLUTO_850` `16/0/0` clusters, $p_{\mathrm{Holm}} < 0.001$).

#### 8A-2c · Covariance-Orthogonal Surgical Belief Revision (`C_new Sigma_0 q = 0`, `T13`) & Huber–Chernoff Misspecified Anti-Collapse (`T9`)
- **Surgical Belief Revision Suite** ($\theta \in \mathbb{R}^6$, correlated prior covariance $\Sigma_0 \succ 0$ fitted directly from empirical `CTTC_X310` pilot estimation errors, with strong off-diagonal correlation $|\rho(\phi_{\mathrm{prop}}, \omega_{\mathrm{cfo}})| > 0.65$ and $|\rho(\alpha_{\mathrm{agc}}, \gamma_r)| > 0.50$; $N_{\mathrm{mc}} = 65,536$):
  1. **Covariance-Orthogonal Protected Fact $q_{\mathrm{cov}}$** ($C_{\mathrm{new}}\Sigma_0 q_{\mathrm{cov}} = 0$, explicitly chosen with $C_{\mathrm{new}} q_{\mathrm{cov}} \ne 0$): Verify max posterior mean drift $\max_y |\mu_1(y)^\top q_{\mathrm{cov}} - \mu_0^\top q_{\mathrm{cov}}| < 10^{-12}$ AND posterior variance drift $|q_{\mathrm{cov}}^\top(\Sigma_1 - \Sigma_0)q_{\mathrm{cov}}| < 10^{-12}$.
  2. **Euclidean-Orthogonal Negative Control $q_{\mathrm{euc}}$** ($C_{\mathrm{new}} q_{\mathrm{euc}} = 0$, $C_{\mathrm{new}}\Sigma_0 q_{\mathrm{euc}} \ne 0$): Verify **strictly nonzero collateral drift** ($\mathbb{E}[(\mu_1(Y)^\top q_{\mathrm{euc}} - \mu_0^\top q_{\mathrm{euc}})^2] > 0.05\, q_{\mathrm{euc}}^\top\Sigma_0 q_{\mathrm{euc}}$ and variance shrinkage $> 5\%$), proving Euclidean orthogonality fails under correlated physical priors!
  3. **Pre-Revision Predictive Audit (`T13`)**: Verify pre-revision predictive law $\mathcal{N}(C_{\mathrm{new}}\mu_0, C_{\mathrm{new}}\Sigma_0 C_{\mathrm{new}}^\top + R_{\mathrm{new}})$ achieves nominal 95% coverage $\in [0.945, 0.955]$ on unseen `CTTC_X310` & `PLUTO_850` probe updates.
- **Misspecified Softmax Anti-Collapse & Sharp `TV < Gamma_0 / 2` Stability (`M9.3(2)`)**:
  - *Synthetic Voronoi-Boundary & Far-Tail Verification*: Test v2.1 prior-exponent Huber–Chernoff bound (`s_m* = 0.005, Psi = 0.25` at $\mu_1=0, \mu_2=100, \mu_{\mathrm{true}}=49.5$ with skewed prior $\pi_2/\pi_1 \in \{0.01, 1, 100\}$) + sharp MAP stability (`TV < Gamma_0/2` $\implies$ `0.00%` decision flips vs flips above `Gamma_0/2`).
  - *Real-SDR Out-of-Model Conflict Detection (`OFDM_435` `TTIs 655–665` Sync-Loss Burst + `CTTC_X310` `f708_snr10` `26%` Spur)*: Compare closed-world multi-hypothesis softmax (`m ∈ {1..R}`) against **diffuse-conflict-augmented (`m = 0`) + $\chi^2$-gated** receiver. Verify: (a) closed-world posterior falsely concentrates to $w_{m^*} > 0.95$ on hardware sync-loss bursts `TTIs 655–665`, inflating Bit NLL; (b) `m = 0` conflict augmentation drives $w_0 > 0.80$ on `TTIs 655–665` (AUROC `> 0.95` separating burst vs normal TTIs), slashes burst Bit NLL by `> 25%` (`p_Holm < 0.01`), and localizes the maximally conflicting pilot/subcarrier coordinate $j^\star$!
- **Pre-Registered Gates (8A-2c)**: Exact `1e-12` covariance-orthogonal invariance + `> 5%` Euclidean-orthogonal collateral drift; `0` Huber–Chernoff / MAP stability violations; real `OFDM_435` burst conflict AUROC `>= 0.95` and burst NLL reduction `CI_lo > 0.05 nat`.

#### 8A-2d · M5 Shared-Action One-Shot Rate & Exact $(2K_0-1)$-Free Fold / Cycle-Slip Floors (`M5.1–M5.2`)
- **Compact High-Precision CPU Verification** ($N_{\mathrm{mc}} = 131,072$ per point):
  1. *Class I Bi-Lipschitz Rate*: Sweep $b \in \{1..6\}, \sigma \in \{0.01, 0.05, 0.2, 1.0\}$; confirm modulo-$2^b$ lattice code matches $\Theta(2^{-2b}\min(1, (1+b\ln 2)s^2))$ across unsaturated/saturated transition and never violates the `1/1200` Quantile-Pairing lower bound.
  2. *Class II Periodic Phase Fold & Cycle-Slip Floors*: Verify optimal shared-action MSE on $\psi(x, a) = \cos(2\pi K_0(x-a))$ hits exact **`1/48 = 0.020833`** ($K_0=N=1$) and **`1/162 = 0.006173`** ($K_0=0.75, N=1$) to TOST $\delta = 0.001$, and respects the $2\times$ sharpened cycle-slip floor ($\kappa_{\mathrm{slip}} \in \{1/2, 1\}$) across $K_0 \in \{2, 4, 6\}$.

---

### Module 8A-3: BSS `1.000` Non-Adaptive Replay Pool & Deep Binary-Modular Quantized ReLU (`M6 + M7`)

**Governing Lean-Verified Theorems (`M6M7HostFrontier.lean`, `#63`)**: `exp_sum_zeros_bound`, `exp_poly1_zeros_bound`, `weighted_rolle_iter`, `boundary_exp_poly1_annihilated`, `deep_relu_binary_mod_exact`, `deep_relu_binary_mod_bounded`, `bss_cs_shift_ineq`, `bss_tight_step_count_bound`, `aug_pool_gram_psd`, `aug_pool_unit_completion`, `carleman_kappa_kernels`, `carleman_uniform_two_cue_lower`.

#### 8A-3a · Exact BSS `L <= min(ceil(r(sqrt(K)+1)^2), floor(Kr)+s)` Non-Adaptive Replay Pool & `1.000` Leading Constant (`M7.1–M7.3`)
- **Exact Pool Construction & Replay Matrix**:
  - Implement Kiefer–Wolfowitz optimal design + zero-sqrt weighted Cauchy–Schwarz BSS barrier ($\delta = 1/(1+u)$, repetitions with independent noise explicitly allowed!) + causal augmented-space orthonormal completion $\tilde{u}_t = v_t + \sqrt{1 - \|v_t\|_2^2}\, e_{L+t}$.
  - Sweep $(r, K) \in \{(4, 1), (4, 4), (4, 16), (8, 1), (8, 4), (8, 16), (16, 4)\}$ on BOTH synthetic Chebyshev/Fourier compact action sets AND **real `OFDM_435` 101-subcarrier rank-$r$ SVD pilot basis** ($r \in \{4, 8\}$ on `240` test TTIs!):
    - Locked pool ceilings (`protocol_math_audit.json`): `(r=4, K=16) -> L_opt = 75` (`1.17× rK` vs old `r^2 K = 256`, **`3.41×` reduction**); `(r=8, K=16) -> L_opt = 165` (`1.29× rK` vs old `1,024`, **`6.21×` reduction**); `(r=16, K=4) -> L_opt = 144` (`2.25× rK` vs old `1,024`, **`7.11×` reduction**).
  - *Exact Conditional Innovation & Branching Policy Audit* ($N_{\mathrm{mc}} = 131,072$): Execute a 2-branch adaptive policy $\pi$ (branching action $a_2$ on $\operatorname{sign}(\tilde{Y}_1)$) via causal pool replay vs live adaptive reads:
    - Confirm conditional innovation normality $Q_{t-1}\tilde{Z} \mid (\mathcal{H}_{t-1}, x) \sim \mathcal{N}(0, Q_{t-1})$ passes KS normality ($p > 0.05$ in every branch) and empirical TV between true-sensor $P_f^\pi$ and replayed $S Q_f$ stays strictly below the **sharpened Neon-Astra bound** $(1 + \sqrt{2L/(\pi K)})\frac{\sqrt{K}e_0}{2\nu}$ (`#55`).
    - **Mandatory Negative Control (`leaked_H0`)**: Leak $\operatorname{sign}(Z_1)$ into initial seed $\mathcal{H}_0$; verify replay breaks independence (`mean innovation bias >= 0.10`, hard veto triggered!).
  - *Common-Pool Lower Bound (`M7.3`)*: On $r=8, K=4$, sweep pool size $L \in \{12, 16, 20, 24, 32\}$; confirm every pool with $L < (1 - \sqrt{2\pi e}\cdot 0.05)^2 rK = \mathbf{20.14}$ violates worst-case TV $\le 0.05$ (`CI_lo > 0.05`), validating the exact `1.000` leading constant!
  - *Real `OFDM_435` Pilot-Replay Validation*: Reconstruct active multi-step pilot queries across all `101` subcarriers of `OFDM_435` (`240` test TTIs, `G=12` blocks) from a **fixed non-adaptive BSS pool** of $L \le 32$ (`r=8, K=1`) or $L \le 69$ (`r=8, K=4`) subcarriers, matching live adaptive pilot queries' channel NMSE within theoretical approximation error (`12/0/0` blocks beating uniform random pilot subsampling of equal size $L$, $p = 0.00049$).
- **Pre-Registered Gates (8A-3a)**: `100%` of $(r, K)$ designs satisfy $L_{\mathrm{emp}} \le L_{\mathrm{opt}}$ and $C^\top C \succeq KrM$; branching replay TV strictly below Neon-Astra bound while `leaked_H0` negative control flags bias `> 0.08`; `M7.3` lower-bound pools fail TV $\le 0.05$; real `OFDM_435` BSS pool beats equal-$L$ random subsampling (`p_Holm < 0.01`).

#### 8A-3b · Deep Binary-Modular Quantized ReLU (`u_0 in [-3/8, 3/8]`) vs Shallow ReLU, Clamped Polynomial & LUT (`M6.1–M6.5`)
- **Head-to-Head Readout Frontier Suite** on the A2 continuous-source benchmark ($F(s) = s + e^s$, $t \in \{0, 1/2, 1\}$, $\sigma^2 = r = \sqrt{\varepsilon}$, $N_{\mathrm{mc}} = 262,144$ draws/point):
  - Sweep target accuracy $\varepsilon \in \{10^{-3}, 10^{-4}, 10^{-6}, 10^{-8}\}$ AND direct ladder depths $k \in \{4, 6, 8, 10\}$ comparing 5 readout families at matched persistent cache $b_{\mathrm{pers}}$:
    1. **Deep Constant-Width Binary-Modular ReLU (`Thm M6.4`)**: $D = k + 1$ layers, $2(k+1)$ scalar ReLUs, saturating contiguous-bin ADC $F = \log_2(1/H) + O(1)$, explicit dyadic scale shifts ($W_{\mathrm{word}} = \frac{1}{2}\log_2(1/\varepsilon) + O(1)$ live register bits!).
    2. **Shallow Trapezoidal ReLU Staircase (`Thm M6.3`)**: $2(2^{k+1}-1)$ ReLUs matching `N r^2 sqrt(W) = Theta(1)` to $O(1)$.
    3. **Zero-Truncated Degree-$d$ Polynomial (`Lemma M6.2(3)`, `S(q'') <= d + 2`)**: Clamped Clenshaw polynomial reader (`d = Theta(1/H)`, scratchpad $O(d \log(1/\varepsilon))$).
    4. **Direct Contiguous-Bin LUT**: Table size $2^F = \Theta(1/H)$ entries.
    5. **Exact-Real Repeated-Squaring Circuit (`Thm M6.5`) + Fixed-Point Overflow Negative Control**: Float64 exact-real squaring (with Neon `#55` anti-cancellation shift $k \mapsto k + \lceil\log_2 m_0\rceil$) succeeds at $D_\times = O(\log(1/H))$, **paired with** fixed-point `int32` unclipped squaring explicitly demonstrating Gaussian-tail register overflow (`Thm M6.5(3)` separation warning!).
  - **Endpoint Obstruction Check (`Thm M6.2`)**: At $\varepsilon = 10^{-6}$, compare best achievable MSE under exact $b_{\mathrm{pers}} = \frac{7}{8}\log_2(1/\varepsilon) = 17.440$ bits vs endpoint-surcharged $b_{\mathrm{pers}} = 17.440 + \frac{1}{4}\log_2\ln(1/r) + c_0$ (`+0.697` bit surcharge), confirming strict empirical failure of exact $N = \varepsilon^{-7/8}$!
- **Pre-Registered Gates (8A-3b)**:
  1. `deep_relu_binary_mod_exact`: **EXACT `0 / 262,144`** index errors on $|e| \le 5/16$ margin; **EXACT `0 / 1,000,000`** violations of universal residual invariant $u_0 \in [-3/8, 3/8]$ across $u \in [-10^4, 10^4]$.
  2. Full unclipped Gaussian MSE $\le \varepsilon$ (`CI_hi <= 1.05 * eps`) for Deep ReLU at every $\varepsilon$, using **$2(k+1) = 14$ ReLUs vs $254$ Shallow ReLUs at $\varepsilon = 10^{-8}$** (and **$22$ vs $2,046$ ReLUs [$93\times$ compression] at $k = 10$**) with live scratchpad $O(\log(1/\varepsilon))$.
  3. Clamped degree-$d$ polynomial satisfies empirical `S(q'') <= d + 2` (`0` violations) and fixed-point unclipped squaring triggers overflow negative control.

#### 8A-3c · Uniform-Product-Prior Jointly-$C^\infty$ Carleman 2-Cue Witness (`M7.5`)
- Compact CPU confirmation ($N_{\mathrm{mc}} = 65,536$, $\kappa = 2.0$, $\eta \in \{10^{-2}, 10^{-3}\}$): verify under **strictly uniform** $(x, w, h)$ and jointly-$C^\infty$ $F_{\kappa,\mathrm{unif}}$, the 2-call adaptive policy achieves binary risk $< \eta/4$ (`CI_hi <= 0.30 * eta`), while uniform-grid query-blind preselected policies require $K_{\mathrm{pre}} \ge (3/32)^{2/3}\exp(\frac{1}{3}(\ln(1/\eta))^{1/2})$ to reach risk $\le \eta$, certifying the exact non-parametric boundary of M7.2.

---

## 4. Stage 8B — Surgical `google-colab-cli` GPU Suite (`Qwen/Qwen3.5-4B`, `Qwen/Qwen3.5-9B`, `Qwen/Qwen3.8-27B`)

**Hard Unlock Gate**: Stage 8B **DOES NOT LAUNCH** until:
1. *(SATISFIED — Gate 0 COMPLETE)* All 3 Lean 4.36.0 Track A modules (`M8MemoryTradeoff.lean` `27` thms `#58`, `M6M7HostFrontier.lean` `22` thms `#63`, `M9M5FeedbackIdent.lean` `20` thms `#66` — **`69` verified root theorems**, `4,188` lines, `0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`) show `VERDICT: VERIFIED BY LEAN 4 KERNEL`; **AND**
2. Stage 8A (`8A-1`, `8A-2`, `8A-3`) completes on CPU with **`0 FAIL`**, **`0 INCONCLUSIVE`** on all primary gates, and **`100%`** negative-control trigger rate.

**Pinned Exact Model Checkpoints & Hardware Contract (Exact Parity with Stage 7)**:
- **`4b`**: `Qwen/Qwen3.5-4B` @ rev `851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a`, `BF16` (`32L`, $D=2560$, `4.21B` frozen params), single L4 (`22.03 GiB`).
- **`9b`**: `Qwen/Qwen3.5-9B` @ rev `c202236235762e1c871ad0ccb60c8ee5ba337b9a`, `Mixed-NF4` (`32L`, $D=4096$, `6.54B` frozen params; W4 Thm 2 audit: `96` MLP NF4, `0` forbidden quantized), single L4.
- **`27b`**: `Qwen/Qwen3.8-27B` @ rev `37561816e66b5b9153b1b64c10968c18c1e6f4a0`, `Mixed-NF4` (`64L`, $D=5120$, `25.62B` frozen params; W4 Thm 2 audit: `192` MLP NF4, `0` forbidden quantized, `304` non-MLP BF16), **bit-exact 2-bank layer-streamed L4** (`max_abs_err = 0.0` inline pre-run self-test mandatory!).
- **Strict Colab Hygiene**: `HF_HOME=/content/hf_cache` (local NVMe, never Drive FUSE!), `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, label-blind 32-sample dry-run VRAM/finite audit before every GPU pass, atomic result writes via `stage7_bridge_worker.py` Drive outbox.

---

### Step 8B-0 (`0.00 CU` GPU — Mandatory Pre-GPU Diagnostic on Existing Stage 7 `.pt` Taps)

Before spending **a single GPU second**, run `stage8b0_cached_tap_audit.py` on CPU against the ALREADY-EXTRACTED Stage 7 taps (`work/stage7_taps/stage7_phase2_{4b_bf16,9b_mixed_nf4,27b_mixed_nf4}_taps.pt`, `2,048` packets × `4` depths × `2` positions × `4` modes):

1. **5-Term Late-Layer Decomposition & Overconfidence Audit (`Thm T11.1(2)` & `T11.3(1)`)**:
   - On `L16/L32/L48/L64 × {last_soft, last_prose}`, fit dev-calibrated **post-hoc temperature scaling** $T^*_\ell > 0$ on `tier1_affine` & `tier2_gelu96` logits. Quantify how much of 27B's sharp `L48 -> L64` jump (`1.91 -> 7.18` `last_soft` NLL; `8.18 -> 7.18` `last_prose` NLL) is pure logit-scale overconfidence ($\Delta(R-G)$) versus genuine whitened singular-spectrum / rank collapse!
   - Measure top-16 whitened signal-to-noise singular values and effective rank $\operatorname{erank}(\Sigma_{\mathrm{sig}}\Sigma_{\mathrm{noise}}^{-1})$ at every depth (Pre-RMSNorm Jacobian audit per `#41`).
2. **Zero-GPU Multi-Tap Schur-Complement / BLUE Fusion (`Thm T11.3(2)`)**:
   - Evaluate `RMSNorm`-standardized linear/ridge fusion heads on:
     - `F1_L16_L32_L48_soft`: `[RMSNorm(h^(16)_soft), RMSNorm(h^(32)_soft), RMSNorm(h^(48)_soft)]`
     - `F2_L16_soft_L48_prose`: `[RMSNorm(h^(16)_soft), RMSNorm(h^(48)_prose)]` (Neon `#55` late-fusion blueprint!)
     - `F3_all_early_mid`: `[RMSNorm(h^(16)_soft), RMSNorm(h^(16)_prose), RMSNorm(h^(32)_soft), RMSNorm(h^(48)_soft)]`
   - Score on Stage 7's exact sealed Stage 6 menu (`512` holdout test) vs `S0_L16_last_soft` (`0.2117` / `89.26%`) and `pre_host_connector_16b` (`0.1459` / `93.36%`).
- **Pre-GPU Hard-Stop Gate (8B-0)**:
  - Record exact Schur gain $\Delta\mathrm{NLL}_{\mathrm{Schur}} = \mathrm{NLL}(S_0) - \mathrm{NLL}(F_{\mathrm{best}})$ and temperature-calibrated `L64_last_prose` accuracy.
  - **Zero-Wasted-GPU Shortcut**: If temperature scaling alone restores 27B `L64_last_prose` accuracy $\ge 75\%$ AND `F2` closes $\ge 75\%$ of `-0.0657 nat` (`menu NLL <= 0.162`), then **Stage 8B-2b GPU shortcut training is SKIPPED** (saving `1.32 CU`!) and Stage 8B focuses its entire GPU budget on **8B-1**! Otherwise (expected: `L64_last_prose` has genuine representation attenuation `13.28%` acc, untouched by monotonic temperature scaling!), Step 8B-0 quantitatively justifies and unlocks **8B-2b**.

---

### Step 8B-1 (`T11.2 + T10/T12/T20` — STRICT HOST-ADVANTAGE BENCHMARK)

**Scientific Objective**: Theorem T11.1 proved that on a single fixed task (Stage 7), Data Processing Inequality forces $R^\star(H_\ell, Q) \ge R^\star(X_{\mathrm{pre}}, Q)$. Theorem T11.2 (`M6M7HostFrontier.lean`, `#63`) proves the **exact structural regimes** where a language host **STRICTLY beats** both task-isolated direct connectors AND fixed-schema parsers under matched visible waveform data, matched query reveal timing, matched reread budget $K$, and matched EM calibration labels (`T20`), while honestly confirming that an **oracle-grammar cross-task-sharing direct connector** ties/beats the host!

#### 8B-1 Benchmark Architecture (`2,816` Independent Packets: `1,024` Train / `512` Dev / `1,280` Holdout Test)
Grounded on unified 16-bit dual-cache EM packets PLUS real `CTTC_X310` & `PLUTO_850` physical descriptors (unit-bearing CFO in Hz/rad/s, SNR in dB/linear, multi-window phase jumps, hardware EVEN/ODD bit alignment), partitioned into two complementary sub-benchmarks:

1. **8B-1A · Zero-Slack $\mathbb{F}_2^6$ Shared Compositional Physical-Operator Calibration (`Thm T11.2(1a)` + `T10/T12`)**:
   - Define $d = 6$ physical-operator primitives $\phi_1, \dots, \phi_6 \in \mathbb{F}_2$ over cached 5-window EM state $x$:
     1. $\phi_1$: I-axis quadrant sign ($\mathbf{1}[\Re(h_{t_1}) < 0]$)
     2. $\phi_2$: Q-axis quadrature sign ($\mathbf{1}[\Im(h_{t_1}) < 0]$)
     3. $\phi_3$: CFO drift direction ($\mathbf{1}[\omega_{\mathrm{cfo}} > 0]$, expressed across unseen unit conversions `Hz`, `rad/s`, `deg/ms`)
     4. $\phi_4$: Cross-window phase jump ($\mathbf{1}[|\Delta\phi(t_a, t_b)| > \pi/2]$)
     5. $\phi_5$: Relative amplitude ordering ($\mathbf{1}[|h_{t_b}| > |h_{t_a}|]$, expressed in `dB` or linear ratio)
     6. $\phi_6$: Reference freshness vs stale boundary ($\mathbf{1}[\hat{\rho} > \rho_*]$)
   - Unknown shared hardware/session calibration key $\theta \in \mathbb{F}_2^6$ (modeled on CTTC's real EVEN/ODD bit-offset & IQ-polarity convention), fixed within an episode/session and calibrated strictly from **6 atomic single-primitive NL tasks** (`S_train`, weight-1 masks $\{e_1, \dots, e_6\}$, `1,024` labeled EM packets).
   - **Held-Out Test (`1,280` packets across `20` UNSEEN compositional NL tasks, weights $s \in \{2, 3, 4\}$, `0%` task overlap with `S_train`)**: Each query $q$ describes a novel physical combination in free-form English/Chinese prose (e.g., *"Convert the estimated frequency drift over 2.5 ms to radians, check whether its sign disagrees with the I-quadrant polarity of window 1 after accounting for the session calibration convention"*) defining $\phi(q, x) \in S_{\mathrm{all}} \setminus S_q$ and target $Y = f(q, x) \oplus \phi(q, x)^\top \theta$.
   - Exact T11.2(1a) theoretical prediction: `direct_task_isolated` has $S_q = \{0\} \implies R_{\mathrm{iso}} = \mathbf{0.500}$ (`0.6931 nat`); an NL-grounded host spanning $S_{\mathrm{all}} = \mathbb{F}_2^6$ drives error toward $R_{\mathrm{all}} + \delta_{\mathrm{DPI}} + \delta_{\mathrm{sem}} \ll 0.500$!

2. **8B-1B · Independent Hidden-Key Unseen-Task & Schema-Incomplete Active Evidence-Read Routing (`Thm T11.2(1b, 2, 3)` + `T12/T20`)**:
   - $M = 32$ physical query tasks with **independent task-specific hidden keys** (each specifying a target physical evidence direction $h(q) \in \mathbb{R}^m$, $m = 8$, active read budget $K = 2$, noise $\sigma = 1.0 \implies \lambda = 2, q_{\mathrm{rank}} = 2$, exact T11.2(2) isotropic threshold **$\cos^2\theta > \frac{q_{\mathrm{rank}}(1+\lambda)}{m(q_{\mathrm{rank}}+\lambda)} = 0.1875$**!).
   - Calibration visits $n_{\mathrm{EM}} = 16$ tasks (`1,024` packets), testing on the **16 strictly unseen tasks** ($p_{\mathrm{unseen}} = 1.0$ on held-out slice; overall $p = (1 - 1/32)^{16} = 0.6017$ under random-draw parity).
   - **Schema-Incomplete Split (`50%` in-schema / `50%` out-of-schema)**: A fixed rigid regex/JSON schema parser $S(Q)$ captures the 50% canonical queries ($I(T; Q \mid X, S) = 0$) but drops free-form physical qualifiers on the 50% out-of-schema queries (e.g., excluding a spur-corrupted window or switching reference frame, inducing $I(T; Q \mid X, S) \ge 0.30$ nat!).

#### 8B-1 Mandatory 7-Arm T20 Fair-Attribution Matrix (Identical $X$, Query Timing, $K=2$, and $n_{\mathrm{EM}}$)

| Arm ID | Cross-Task Label Sharing? | NL Grounding Source | Exact Theoretical Role (`T11.1–T11.2`, `T20`) |
| :--- | :---: | :--- | :--- |
| **A1 `direct_task_isolated`** | **NO** ($S_q$) | None (task-ID head) | Baseline isolated connector: must collapse to chance (`0.6931 nat` / `50%`) on unseen tasks (`T11.2(1a,1b)`). |
| **A2 `direct_shared_blind_text`** | **YES** ($S_{\mathrm{all}}$) | Frozen TF-IDF / hash of $Q$ (no pretrained semantics) | Proves cross-task pooling WITHOUT pretrained compositional NL fails on unseen phrasings/units! |
| **A3 `fixed_schema_direct_shared`** | **YES** ($S_{\mathrm{all}}$) | Rigid rule/regex schema parser $S(Q)$ | Exact `T11.2(3)` test: matches/beats host on **in-schema** slice, **strictly loses** on **out-of-schema** slice! |
| **A4 `direct_shared_oracle_grammar`** | **YES** ($S_{\mathrm{all}}$) | **Oracle symbolic parser** revealing exact $\phi(q,x), h(q)$ | **HONEST SCIENTIFIC CEILING (`#40`)**: By DPI (`T11.1`), A4 must tie or beat A6 — proves host wins via NL-EM grounding, not magic! |
| **A5 `llm_host_erased_mismatched`** | **YES** | Full LLM host, **erased / mismatched waveform $X$** | **T12 Waveform-Replacement Veto**: Must collapse to blind/chance (`0.6931 nat`) — vetoes language-template hallucinations! |
| **A6 `llm_host_stage8_{4b,9b,27b}`** | **YES** | Frozen `Qwen3.5-4B / 9B / 3.8-27B` (0 host backprop; taps + optional 8B-2 shortcut) | **PRIMARY HOST ARM**: Evaluates both compositional answer NLL/Acc (`8B-1A`) AND active $K=2$ evidence-read routing (`8B-1B`, $\cos^2\theta > 0.1875$). |
| **A7 `pure_physical_oracle`** | Oracle | Exact $\theta$ + exact grammar | Exact Bayes lower bound on NLL. |

#### 8B-1 Pre-Registered Hard-Stop Escalation Gates (`4B -> 9B -> 27B`, Bonferroni $\alpha = 0.05/12$)
1. **Run `4B (BF16)` first (`~8 min` L4, `~0.22 CU`)**:
   - **Veto Gate 8B-1.V1 (T12 Waveform Grounding)**: `A6_4b` beats `A5_erased` AND `A5_mismatched` by Bonferroni `CI_lo > +0.15 nat` on unseen tasks (else **HARD STOP** — abort 9B/27B!).
   - **Veto Gate 8B-1.V2 (T11.1/T20 Scientific Integrity)**: `A4_oracle_grammar` NLL $\le$ `A6_4b` NLL + `0.02 nat` (verifies zero label leakage!).
   - **Primary Gate 8B-1.P1 (Strict Host Advantage vs Isolated & Blind-Shared)**: On `1,280` unseen compositional test packets, `A6_4b` beats BOTH `A1_direct_task_isolated` AND `A2_direct_shared_blind_text` by Bonferroni `CI_lo > +0.15 nat` (`acc_gain CI_lo > +12 pp`).
   - **Primary Gate 8B-1.P2 (Strict Host Advantage vs Fixed Schema on Out-of-Schema)**: On the 50% out-of-schema slice (`640` pkts), `A6_4b` strictly beats `A3_fixed_schema_direct_shared` by Bonferroni `CI_lo > +0.08 nat`, while honestly reporting the in-schema difference!
   - **Primary Gate 8B-1.P3 (Active Evidence-Read Routing, `T11.2(2)`)**: On unseen `8B-1B` tasks ($m=8, K=2, \sigma=1$), `A6_4b` achieves directional alignment `mean(cos^2 theta) CI_lo > 0.25` (strictly exceeding T11.2(2) threshold `0.1875`) and beats `A1` / blind tight-frame read gain by Bonferroni `CI_lo > +0.05`.
2. **Escalation Rule**:
   - **ONLY if 4B passes V1, V2, and $\ge 2/3$ of `{P1, P2, P3}`** $\implies$ run `9B (Mixed-NF4, ~11 min L4, ~0.34 CU)`.
   - **ONLY if 9B passes V1, V2, and `{P1, P2, P3}`** $\implies$ run `27B (Mixed-NF4 bit-exact 2-bank L4, ~30 min L4, ~1.48 CU)` and verify monotonic scaling of unseen compositional semantic accuracy (`27B >= 9B >= 4B` or smaller $\delta_{\mathrm{sem}}$ on hard unit/frame compositions!).

---

### Step 8B-2 (`T11.3 + T19` — Multi-Tap Schur Fusion & Pre-Cliff BF16 `L16 -> L48` Gated Residual Shortcut)

**Scientific Objective**: Test Theorem T11.3 & Neon `#55` Addendum's exact architectural prescription — whether restoring early-layer physical state (`L16` on 64L 27B; `L8` on 32L 4B/9B) into the **pre-cliff** semantic layer (`L48` on 27B; `L24` on 4B/9B — **NOT** raw `L64`!) via a zero-initialized, W4-Theorem-2-compliant BF16 low-rank gated residual shortcut closes Stage 7 27B's **`-0.0657 nat`** pre-host gap (`0.2117` vs `0.1459`) AND rescues `L64_last_prose` from its collapsed **`13.28%`** (`7.18` NLL) to functional late-layer prose integration!

#### 8B-2 Exact Architectural Specification (Zero Host Weight Modification; W4 Theorem 2 Compliant)
For host hidden dimension $D$ (`4B: 2560, 9B: 4096, 27B: 5120`), early tap $\ell_{\mathrm{early}} = L/4$ (`L8` / `L16`), pre-cliff injection layer $\ell_{\mathrm{inj}} = 3L/4$ (`L24` / `L48`), bottleneck rank $r_{\mathrm{tap}} = 64$:
$$h^{(\ell_{\mathrm{inj}})}_{\mathrm{out}} = h^{(\ell_{\mathrm{inj}})} + \tanh(\alpha_{\mathrm{gate}}) \cdot W_{\mathrm{up}}\!\Bigl(W_{\mathrm{down}}\bigl(\operatorname{RMSNorm}(h^{(\ell_{\mathrm{early}})})\bigr)\Bigr),$$
with $W_{\mathrm{down}} \in \mathbb{R}^{D \times 64}$ (Kaiming-init), $W_{\mathrm{up}} \in \mathbb{R}^{64 \times D}$ (**strictly zero-init**), $\alpha_{\mathrm{gate}} = 0$ (**strictly zero-init**, guaranteeing bit-exact identity to frozen host at step 0!), stored and computed **strictly in BF16** while keeping all 96/192 host MLP projections in NF4 (`audit_mixed_nf4_layout == PASS`):

| Model Scale | Injection Path | Exact Shortcut Params ($2 r_{\mathrm{tap}} D + 1$) | Exact BF16 Memory (`10^6` B / MiB) | Training Engine on Single L4 (`22.03 GiB`) | Peak VRAM / Wall / Est. CU |
| :--- | :---: | ---: | :---: | :--- | :---: |
| **`Qwen/Qwen3.5-4B`** (`BF16`) | `L8 -> L24` | `327,681` | `0.655 MB` (`0.625 MiB`) | Frozen `L0..L23` cached; checkpointed `L24..L31` (8L) | `~6.8 GiB` / `8 min` / **`0.25 CU`** |
| **`Qwen/Qwen3.5-9B`** (`Mixed-NF4`) | `L8 -> L24` | `524,289` | `1.049 MB` (`1.000 MiB`) | Frozen `L0..L23` cached; checkpointed `L24..L31` (8L) | `~7.2 GiB` / `11 min` / **`0.42 CU`** |
| **`Qwen/Qwen3.8-27B`** (`Mixed-NF4`) | **`L16 -> L48`** | **`655,361`** | **`1.311 MB` (`1.250 MiB`)** | **Bank-1b Engine**: Frozen `L0..L47` cached in CPU RAM (`~0.50 GiB` for `h_16, h_48`); load ONLY `L48..L63` + `norm` (`16L` Mixed-NF4, `~4.5 GiB`) with frozen-weight grad-checkpointing! | **`~7.5 GiB` / `15 min` / `0.65 CU`** |

> **Why Bank-1b Is Uniquely Optimal on L4**: Caching full-sequence BF16 `(h_16, h_48)` during Bank 0 / Bank 1a (already extracted once in the frozen forward pass!) requires only `2 × 2048 × 24 × 5120 × 2B ≈ 1.00 GiB` of Colab's `52 GiB` CPU RAM. Training the `1.31 MB` shortcut through frozen `L48..L63` then fits in **`7.5 GiB` VRAM on a single L4** with ZERO host parameter updates, ZERO A100/H100 dependency, and **`~0.65 CU`** total cost!

#### 8B-2 Mandatory 6-Arm Ablation & Controls (Evaluated on BOTH Stage 7 `512` Sealed Menu AND 8B-1 `1,280` Unseen Compositional Prose)

| Arm ID | GPU Cost | Description | Scientific Purpose |
| :--- | :---: | :--- | :--- |
| **`S0_single_tap_baseline`** | `0.00 CU` | Frozen Stage 7 `L16_last_soft` (`0.2117` / `89.26%`) & `L64_last_prose` (`7.18` / `13.28%`) | Exact frozen baseline anchor. |
| **`S1_temp_cal_L48_L64`** | `0.00 CU` | Dev-calibrated scalar temperature scaling on `L48`/`L64` probes (from Step 8B-0) | Separates logit overconfidence from true representation loss (`Thm T11.3(1)`). |
| **`S2_multitap_schur_blue`** | `0.00 CU` | Zero-backprop multi-tap BLUE/Schur fusion `[RMSNorm(h^(16)), RMSNorm(h^(32)), RMSNorm(h^(48))]` | Tests exact Theorem T11.3(2) multi-tap gain at zero GPU cost. |
| **`S3_precliff_L16_to_L48`** | `0.25–0.65 CU` | **PRIMARY**: Zero-init `r_tap = 64` BF16 shortcut `RMSNorm(h^(16)) -> L48` (thru frozen `L48..L63` to `L64_last_prose`) | Tests pre-cliff EM-state restoration into late semantic prose layers (`#55`). |
| **`S4_postcliff_L16_to_L64`** | `0.05 CU` | **Neon `#55` Negative Control**: Identical `1.31 MB` shortcut injected directly into collapsed `L64` (bypassing `L48..L63`) | Tests whether late-layer semantic processing (`L48..L63`) genuinely improves compositional NL-EM fusion! |
| **`S5_matched_param_L48_only`** | `0.25–0.65 CU` | **T20 Matched-Parameter Control**: Identical `1.31 MB` (`r_tap = 64`) adapter taking ONLY `RMSNorm(h^(48))` (no `L16` skip!) | Proves rescue stems from restoring `L16` EM state, NOT from adding 655k parameters! |

- **Mandatory NL-Preservation Guard**: Measure frozen-host next-token NLL on a fixed `256`-prompt clean English/Chinese text suite (with zero soft prefix): post-training NLL drift MUST satisfy $|\Delta\mathrm{NLL}_{\mathrm{NL}}| \le \mathbf{0.02\text{ nat}}$ (guaranteed `0.000` at init; hard veto if breached!).
- **Pre-Registered Success Gates (8B-2, Bonferroni $\alpha = 0.05/12$, `4B -> 9B -> 27B` Escalation)**:
  1. **Gate 8B-2.P1 (Late-Layer Prose Rescue on 27B)**: `S3_precliff_L16_to_L48` raises `L64_last_prose` 16-state accuracy from `13.28%` to **`>= 75.0%`** (Bonferroni `CI_lo > +55 pp` vs `S0_L64_prose`) AND strictly beats `S5_matched_param_L48_only` (`CI_lo > +0.15 nat` state NLL).
  2. **Gate 8B-2.P2 (Pre-Host Gap Closure on Stage 7 Sealed Menu)**: On 27B `512` holdout test, the best Stage 8B-2 arm (`S2` or `S3`) beats `S0_L16_last_soft` (`0.2117` nat) with Bonferroni `CI_lo > +0.015 nat` (target menu NLL $\le 0.190$ nat, closing $\ge 33\%$ of the `-0.0657 nat` pre-host gap while retaining $\ge 90.5\%$ menu accuracy!).
  3. **Gate 8B-2.P3 (Pre-Cliff `L48` vs Post-Cliff `L64` Prose Integration, `#55`)**: On Stage 8B-1's `1,280` unseen compositional prose queries, `S3_precliff_L16_to_L48` strictly beats `S4_postcliff_L16_to_L64` on `L64_last_prose` readout by Bonferroni `CI_lo > +0.03 nat` (proving `L48..L63` self-attention/DeltaNet layers actively compose restored EM state with free-form NL queries!).
  4. **Gate 8B-2.V1 (NL-Preservation & Erasure Veto)**: $|\Delta\mathrm{NLL}_{\mathrm{NL}}| \le 0.02$ nat AND `S3` collapses to chance under old-packet erasure (`erasure_gain CI_lo > +0.50 nat`).

---

## 5. Total Compute Budget, Hard-Stop Decision Tree & Execution Workflow

### 5.1 Complete Compute & Wall-Clock Budget (Zero Wasted GPU)

| Stage / Step | Hardware | Max Wall-Clock | Estimated Colab CU | Hard-Stop Trigger |
| :--- | :--- | :---: | :---: | :--- |
| **Stage 8A (`8A-1`, `8A-2`, `8A-3`)** | Local CPU (`1` thread, `< 2.5 GB` RAM) | `< 12 min` | **`0.00 CU`** | Any primary `FAIL`/`INCONCLUSIVE` or negative-control miss $\implies$ **STOP before GPU** |
| **Stage 8B-0 (Cached Stage 7 Taps)** | Local CPU / Colab CPU (`0` GPU) | `< 3 min` | **`0.00 CU`** | If temp-cal + `S2` already solves `L64` collapse & `-0.0657` gap $\implies$ **SKIP 8B-2b GPU** |
| **Stage 8B-1 `4B` (`BF16`)** | Colab L4 (`9.3 GiB` VRAM) | `8 min` | **`0.22 CU`** | Fails V1 (erasure veto), V2 (ceiling), or `< 2/3` of `{P1, P2, P3}` $\implies$ **STOP 8B-1** |
| **Stage 8B-1 `9B` (`Mixed-NF4`)** | Colab L4 (`11.7 GiB` VRAM) | `11 min` | **`0.34 CU`** | Fails V1, V2, or `{P1, P2, P3}` $\implies$ **STOP before 27B** |
| **Stage 8B-1 `27B` (2-Bank L4)** | Colab L4 (`18.0 GiB` VRAM) | `30 min` | **`1.48 CU`** | Final 27B verdict (stop unconditionally) |
| **Stage 8B-2 `4B` (`L8->L24` BF16)** | Colab L4 (`6.8 GiB` VRAM) | `8 min` | **`0.25 CU`** | Fails V1 (NL drift `> 0.02`) or fails to beat `S5` matched-param $\implies$ **STOP 8B-2** |
| **Stage 8B-2 `9B` (`L8->L24` BF16)** | Colab L4 (`7.2 GiB` VRAM) | `11 min` | **`0.42 CU`** | Fails V1 or fails to beat `S5` $\implies$ **STOP before 27B** |
| **Stage 8B-2 `27B` (Bank-1b `L16->L48`)** | Colab L4 (`7.5 GiB` VRAM) | `15 min` | **`0.65 CU`** | Final 27B verdict (stop unconditionally) |
| **TOTAL MAXIMUM (All 3 Scales)** | **Single L4 only (NO A100/H100 required)** | **`98 min`** | **`<= 3.36 CU`** | Early stop on 4B caps worst-case failure spend at **`<= 0.47 CU`**! |

### 5.2 Reproducible `google-colab-cli` / Drive Bridge Execution Contract

1. **Stage 8A Local Validation**: Execute `run_stage8a.py --spec stage8a_cpu_spec.json --out-dir results/stage8a/` (writes `stage8a_1_m8.json`, `stage8a_2_m9_m5.json`, `stage8a_3_m6_m7.json`, and signed `STAGE8A_GATE_VERDICT.json` with SHA-256 hashes).
2. **Stage 8B-0 Pre-GPU Audit**: Execute `run_stage8b0_cached_taps.py --taps-dir /content/drive/MyDrive/EM-FloatFormer-Stage6/work/stage7_taps --out results/stage8b/stage8b0_audit.json` (`0.00 CU`).
3. **Stage 8B-1 & 8B-2 Surgical Colab Execution**: Dispatch via `stage7_bridge_worker.py` (allowlisted `run_python` jobs, never `shell=True`, atomic JSON outbox) in strict ladder order `4b -> gate -> 9b -> gate -> 27b`, verifying inline `bit_exact_2bank_self_test == 0.0` and `passes_w4_theorem2_redline == True` on every Mixed-NF4 run.
4. **Immutable Publication Artifacts**: Every completed run outputs (i) atomic per-module JSON with raw paired arrays/summaries, (ii) `MANIFEST_STAGE8.sha256`, and (iii) transparent `PASS / FAIL / INCONCLUSIVE` scoreboard with zero post-hoc editing of locked thresholds.
