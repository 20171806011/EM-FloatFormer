# Real-SDR / `Qwen3.5-4B-EM` Cross-Pillar CPU Bridge Experiments Report (`P2-5`)

> **Provenance & Hardware Scope Disclosure**:
> - **Data Provenance**: `HISTORICAL_OFFLINE_ARCHIVE` (`rf_wild_cache`, `EMFF_DATA_CACHE/{pluto,cttc}`, `wild_disjoint_bundle_v40.npz`, `stage9b_4b_dissection`); **`FRESH_SHIELDED_OTA_8_4_8_PENDING`** (zero claims of fresh live shielded OTA 8-4-8 acquisition).
> - **Compute & Model Scope**: Executed deterministically on **local Windows CPU** (`cuda_available = false`, **`full_4b_base_weights_loaded = false`**). No 4B LLM base text-generation backbone was loaded into RAM; instead, all evaluations directly executed the **real exported `Qwen3.5-4B-EM v4.0` physical frontend weights** (`em_native_v40.safetensors`: `l0_adapter.*`, `stiefel_pair`, `vernier_op`, `universal_extractor`, `deconf_op`, `stream_gdn_op`, `slot_tokenizer`, `ood_manifold_ref`) alongside `conformal_calibrator_v40.json`, the frozen `s17` equivariant encoder (`origin/main:research/matched_cache/weights/equivariant_b8_s17.npz`), and real 4B layer-dissection trajectory probes (`stage9b_4b_dissection/*.pt`).

---

## 1. Read-Only Input Inventory & Reproduction Commands

| Artifact / Corpus | Role in `P2-5` | Verified Properties |
|---|---|---|
| `rf_wild_cache/manifest.json` | E1, E2 (`C=29`) | `365` verified public SigMF/IQ captures across `29` protocols (`9` datatypes decoded via `load_wild_iq_file`) |
| `Qwen3.5-4B-EM/v40_native_artifacts/wild_disjoint_bundle_v40.npz` | E1, E2, E3 | Capture-disjoint split: `train` (`660` windows / `222` captures), `test_seen` (`262` windows / `133` captures), `test_unseen_ood` (`19` windows / `10` captures, `7` OOD protocols), `16,384` samples/window |
| `EMFF_DATA_CACHE/pluto/QPSKlink.mat` | E1, E2 (`C=4`) | ADALM-PLUTO `850 MHz` QPSK (`Rx_data [7560, 7096] complex128`, `Tx_data [126, 7096]`, Barker-26 header) |
| `EMFF_DATA_CACHE/cttc/work/data/` | E1, E2 (`C=2`) | CTTC Ettus USRP X310 (`433 / 708 / 2450 MHz`, `{0, 10, 20} dB` QPSK `<c8`, `9` captures) + `source_QPSK.dat` |
| `Qwen3.5-4B-EM/v40_native_artifacts/em_native_v40.safetensors` | E2, E3 | Real `v4.0` `l0_adapter.*` weights (`stiefel_composite_gram_err = 3.7656e-07`) + `conformal_calibrator_v40.json` |
| `EM-FloatFormer/research/stage9b_4b_dissection/` | E3 (Part A) | `s3_prefix_gated_shortcut.pt`, `s3_ungated_shortcut.pt`, `traj_probe_s0_{nl,em}.pt`, `traj_probe_s3_{prefix_gated,ungated}_{nl,em}.pt` across tail GDN layers `[24, 25, 26, 28, 29, 30]` |
| `origin/main:research/matched_cache/weights/equivariant_b8_s17.npz` | E2 (T4) | Frozen `s17` QPSK encoder read via `git show` for exact `M01` §7.2 Hermite drift bound verification |

**Reproduction Scripts** (run from repo/scratch with active `assert`s, **never** `python -O`):
- `python -B EMFF_Unified_Prep/experiments/e1_memory_query_scaling.py` → `e1_results.json` (`wall_seconds = 37.347`)
- `python -B EMFF_Unified_Prep/experiments/e2_impairment_u1_drift.py` → `e2_results.json` (`wall_seconds = 149.277`)
- `python -B EMFF_Unified_Prep/experiments/e3_cone_safe_editing.py` → `e3_results.json` (`wall_seconds = 68.294`)

---

## 2. Experiment E1: Bounded-Archive Slack $\varepsilon_{\mathrm{arch}}$ vs. Adaptive Active IQ Reads $K^*$

### 2.1 Setup & Methodology
- **Track A (Capture-Disjoint SigMF Corpus, `wild_disjoint_bundle_v40.npz`)**: `222` independent `train` captures vs. `133` strictly disjoint `test_seen` captures across `7` physical modulation super-families (`FSK_CPM, OOK_ASK, PSK_QAM, OFDM, CSS, FM_ANALOG, MULTI_EMITTER`). Each `16,384`-sample capture is partitioned into `n_slices = 32` non-overlapping micro-slices (`512` complex samples/slice). A hierarchical nested binary-split tree archive $\mathrm{Enc}_b$ ($b \in \{1, 2, 4, 8\}$ bits/capture) trained strictly on `train` shrinks child posteriors toward their direct parent node, enforcing the Data Processing Inequality. We compare:
  1. **Sequential Adaptive Active IQ Reads**: selects unread slices prioritizing burst salience and spatial span, stopping sequentially once posterior confidence reaches $0.90$.
  2. **Matched-$k$ Uniform Block Reads** and **Matched-$k$ Random WOR Reads** (`32` independent WOR draws per capture).
  3. **Finite-Archive Fano Converse Lower Bound**: checked at all `(b_bits, k_reads)` pairs.
- **Track B (Hardware SDR QPSK Archive, Pluto + CTTC)**: `200` aligned ADALM-PLUTO QPSK frames (`pluto_raw_payload_ser = 0.0`) paired with CTTC `9`-capture noise levels (`f2450/f708/f433`, `0/10/20 dB`) under complementary XOR archive budgets $b \in \{1, 2, 4, 8\}$ (`n_word = 16`, `n_exact_xor_bits = min(n_word, 2 * b_bits)`, `hardware_noise_floor = 0.238125`), plus exact `R304-L2` fixed-point roots ($a_{\mathrm{L2}} = 0.172407$, $b_{\mathrm{L2}} = 0.062379$, $\Lambda_{\mathrm{L2}} = 4.278775$, $\delta_* = 0.040870$).

### 2.2 Results (`e1_results.json`)

**Track A — SigMF Archive Bit-Rate & Active Read Scaling (`n_train = 222`, `n_test_seen = 133`, `converse_violations = 0`)**:

| $b_{\mathrm{bits}}$ | Codes | $D_0$ (Zero-Read) | $D_n$ (Full-Read) | $H(T \mid M)$ (nats) | $\varepsilon_{\mathrm{arch}}$ | $K^*_{\mathrm{adapt}}$ ($\tau=0.035$) | $K^*_{\mathrm{WOR}}$ ($\tau=0.035$) | Mean Seq Stop $K$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `1` | `2` | `0.7669` | `0.5263` | `1.6516` | `0.7654` | `6` | `6` | `15.4962` |
| `2` | `4` | `0.6767` | `0.5338` | `1.2750` | `0.5719` | `4` | `6` | `15.3008` |
| `4` | `16` | `0.5639` | `0.5489` | `0.9978` | `0.4294` | `1` | `1` | `13.6842` |
| `8` | `256` | `0.6165` | `0.4887` | `0.8106` | `0.3332` | `3` | `3` | `10.2782` |

- **Capture-Level Paired Contrast (Intermediate Budgets $k \in \{2, 3, 4, 6, 8, 12\}$, $b \in \{1, 2, 4\}$, $n = 133$ captures)**:
  - `pooled_wor_minus_adapt_mean = +0.020872` (`+2.09 pp` error reduction over matched-$k$ random WOR)
  - `95% Bootstrap CI = [+0.005742, +0.036067]`
  - `pooled_p_wilcoxon = 0.006715` (`p < 0.01`, statistically significant advantage of adaptive active IQ reads; peak single-point contrast at `b=2, k=8`: `err_adaptive = 0.4586` vs. `err_random_wor = 0.5242`, `p_wilcoxon = 5.485e-4`).
- **Log-Log Scaling**: `scaling_log_Kstop_vs_log_inv_eps_slope = -0.4755` (higher bit-rate shrinks archive slack $\varepsilon_{\mathrm{arch}}$ monotonically from `0.7654 -> 0.3332` and cuts sequential stopping reads `15.50 -> 10.28`).
- **Track B Hardware Complementary Bit-Rate Scaling (`k = 2`, `n_word = 16`, `n_exact_xor_bits = min(n_word, 2 * b_bits)`, `hardware_noise_floor = 0.238125`)**:
  - `b=1` (`n_exact=2`, `eps=0.4375`): `err_adapt = 0.468125` vs. `err_wor = 0.4996875` (`fano_lb = 0.0148828125`)
  - `b=2` (`n_exact=4`, `eps=0.375`): `err_adapt = 0.4321875` vs. `err_wor = 0.4940625` (`fano_lb = 0.029765625`)
  - `b=4` (`n_exact=8`, `eps=0.25`): `err_adapt = 0.3590625` vs. `err_wor = 0.488125` (`fano_lb = 0.05953125`)
  - `b=8` (`n_exact=16`, `eps=0.0001`): `err_adapt = 0.238125` vs. `err_wor = 0.4575` (`fano_lb = 0.1190625`)
- **Falsification Verdict (E1)**: **PASSED** — Strict monotonic $\varepsilon_{\mathrm{arch}}$ decay with bit-rate, significant capture-level paired advantage of adaptive active IQ reads (`p = 6.715e-3`), and **0 violations** of finite-archive Fano/KL converse bounds across all `44` evaluated regimes.

---

## 3. Experiment E2: Impairment Deconfounding, $U(1)$ Drift Bounds & Negative Controls

### 3.1 Impairment & Equivariance Results (`n_eval_captures = 28`, `stiefel_composite_gram_err = 3.7656e-07`)
- Clean 7-family capture accuracy: `v4.0 Conformal = 0.5714` vs. `Naive Baseline = 0.3929`.

| Transform | Parameter | `v4.0` Spectral/WL `max_abs` | `v4.0` Univ64 `max_abs` | `v4.0` Stream `max_abs` | `v4.0` Conformal Agree | `Naive` Rel $L_2$ Drift | `Naive` Agree |
|---|---|---:|---:|---:|---:|---:|---:|
| $U(1)$ Rot | $\theta = \pi/7$ (non-$C_4$) | `5.960e-08` | `1.377e-04` | `4.172e-07` | `0.8929` | `0.2316` | `1.0000` |
| $U(1)$ Rot | $\theta = \pi/2$ ($C_4$) | `0.0` | `1.907e-06` | `0.0` | `1.0000` | `0.8280` | `1.0000` |
| $U(1)$ Rot | $\theta = -2\pi/3$ (non-$C_4$) | `1.192e-07` | `3.600e-05` | `4.768e-07` | `0.8929` | `1.0543` | `0.9643` |
| $U(1)$ Rot | $\theta = \pi$ ($C_4$) | `0.0` | `0.0` | `0.0` | `1.0000` | `1.2861` | `0.9643` |
| AGC Gain | $g = 0.05$ | `2.037e-05` *(rel $L_2$)* | `3.014e-06` *(rel $L_2$)* | — | `1.0000` | `0.7353` | `0.6429` |
| AGC Gain | $g = 0.25$ | `0.0` | `0.0` | — | `1.0000` | `0.5290` | `0.8571` |
| AGC Gain | $g = 4.0$ | `0.0` | `0.0` | — | `1.0000` | `1.9428` | `0.7857` |
| AGC Gain | $g = 20.0$ | `1.248e-08` | `1.248e-06` | — | `1.0000` | `12.2347` | `0.5000` |

- **Empirical Finding on ADC Quantization Proxy (`deconf[:, 22:28]`)**: While continuous spectral coherence & widely-linear channels (`deconf[:, :22]`), `univ64`, and `stream_gdn` achieve machine-level continuous $U(1)$ invariance (`<= 1.38e-4`), the per-axis I/Q quantization proxy (`deconf[:, 22:28]`) shifts by `0.9999` under non-$C_4$ rotations ($\pi/7, -2\pi/3$) and `0.3003` at $\pi/2$ due to floating-point rounding of `np.round(vals, 6)` unique-level spacings on discrete/real-axis captures—confirming `hardware_deconfounder_v40.py` §2's disclaimer that unique-level spacing is an axis-dependent diagnostic proxy rather than an exact $U(1)$ invariant.
- **Widely-Linear I/Q Imbalance ($g_{\mathrm{imb}} = 0.14, \phi_{\mathrm{imb}} = 0.15$)**: `wl_circularity_mag` increases from `0.0346` to `0.1521` and `wl_mirror_coh_mean` increases from `0.1306` to `0.2235`; `v4.0` preserves `0.5357` accuracy (`agreement = 0.8571`) vs. `Naive = 0.3929`.
- **CFO Ramp (`wild_disjoint` + `s17` `M01` §7.2 Hermite Bound)**:
  - On `wild_disjoint` (`dw in {0.002..0.04}` rad/sample), `v4.0` holds `acc in [0.5357, 0.5714]` (vs. `Naive = 0.3929`) with `even_cyclic_coh_rel_drift` rising smoothly `0.2544 -> 0.4009` vs. `Naive` `0.6082 -> 0.7281`.
  - On the frozen `s17` QPSK encoder (`origin/main`, `omega_base = 0.15`, `s17_base_acc = 0.657318`), empirical shifts for $\Delta\omega \in \{0.002, 0.005, 0.01, 0.02\}$ are `[0.000854, 0.001862, 0.003693, 0.008911]`, strictly obeying the `M01` §7.2 Hermite bounds `[0.028290, 0.070799, 0.142131, 0.288595]`.

### 3.2 Mandatory Negative Controls (`alpha = 0.001`, 99.9% Hoeffding Bands)

| Task | $C_{\mathrm{classes}}$ | Sample Count | Clean Acc | `ZERO_PHASE` Acc | `RAND_PHASE` Acc | 99.9% Hoeffding Band | Verdict |
|---|---:|---:|---:|---:|---:|---:|---|
| Pluto QPSK Symbol Phase | `4` | `1,000` | `1.0000` | `0.2700` | `0.2560` | `[0.1884, 0.3116]` | **PASS** |
| CTTC `v4.0` `deconf_op` CFO Sign | `2` | `200` | `1.0000` | `0.5000` | `0.5450` | `[0.3622, 0.6378]` | **PASS** |
| `rf_wild_cache` Balanced Protocols | `29` | `290` (`365` caps) | `0.5310` | — | `0.0517` | `[0.0000, 0.1490]` | **PASS** |

- *Honest Limitation Note*: On `v40_l0_conformal_rand_phase_ood_rate` (`28` windows), `clean_ood_reject_rate = 0.0` and `rand_phase_ood_reject_rate = 0.0` because `RAND_PHASE` white-noise features fall near high-entropy/broadband family centroids in the 116-d Mahalanobis space; phase-sensitive tasks (`C=2` CFO sign, `C=4` QPSK, `C=29` protocol ID) nevertheless collapse strictly into their exact `1 / C` chance bands.
- **Falsification Verdict (E2)**: **PASSED** — Continuous $U(1)$/AGC invariance verified (`<= 1.38e-4`), `M01` §7.2 Hermite bounds satisfied, and all 5 negative-control assertions (`ZERO_PHASE`, `RAND_PHASE`) fall strictly inside 99.9% Hoeffding bands.

---

## 4. Experiment E3: One-Sided Cone $\mathcal{K}_{\mathrm{safe}}$ + Paired-Covariance SOCP Editing & Prefix Hard-Gating

### 4.1 Part A — `stage9b_4b_dissection` Prefix Hard-Gating Pure-Text Verification
Evaluated on real 4B trajectory probes (`traj_probe_s0_nl.pt`, `traj_probe_s3_prefix_gated_nl.pt`, `traj_probe_s3_ungated_nl.pt`, `traj_probe_*_em.pt`) across `6` tail Gated-DeltaNet layers `[24, 25, 26, 28, 29, 30]` using exact FP64 DeltaNet state replay and transport-key dissipation matrices $W_{a:b} = I - P_{a:b}P_{a:b}^\top$:

| Metric (`n_nl_probes = 2`, `prompt_idx in {6, 2}`) | `S3_prefix_hard_gated` (`alpha_gate = 0.006927`) | `S3_ungated` (`alpha_gate = -0.439453`) |
|---|---:|---:|
| `byte_equal` | **`true`** | `false` |
| `kl_nl_drift` / `ref_256seq_mean_token_kl_nat` | **`0.0` / `0.0`** | `1.997048 nat` *(ref 256 seq)* |
| `max_abs_tensor_diff` (`k_t, alpha_t, beta_t, v_t, q_t`) | **`0.0`** | `6.65625` |
| `max_abs_fp64_state_diff` | **`0.0`** | `1.538333` |
| `max_abs_fp64_y_diff` | **`0.0`** | `0.012469` |
| `max_dissipation_spectral_norm` | **`0.0`** | `0.07000` |
| EM Probe Active Transfer (`em_probe_active_transfer_max_diff`) | `7.496094` | — |

### 4.2 Part B — Real `v4.0` RF Embeddings Safe Editing (`wild_disjoint_bundle_v40.npz`)
- **Splits**: `n_fit = 42` captures, `n_cal = 42` captures, **`n_heldout_test_seen = 91` captures**, `n_unseen_ood = 10` captures (`19` OOD windows across `7` unseen protocols).
- **Protected Old Families** ($\mathcal{P}_{\mathrm{prot}}$): `FSK_CPM, OOK_ASK, PSK_QAM, OFDM, CSS` (`baseline_heldout_prot_acc = 0.6032`, cone tolerance $\tau_{\mathrm{reg}} = 0.015$, $\kappa_t = 1.65$).
- **Target Adaptation Families** ($\mathcal{P}_{\mathrm{tgt}}$): `FM_ANALOG, MULTI_EMITTER` (`baseline_heldout_tgt_acc = 0.3214`).
- **Paired-Covariance SOCP Radius Shrinkage (`M01` Upgrade 3)**: `socp_mean_radius_reduction_ratio = 0.1612` (**16.12%** tighter statistical uncertainty radii than outer box intervals at the optimal mix).

| Policy | `p_mix` | Held-Out Target Prob Gain | Held-Out Target Acc Gain | Held-Out Min Protected Prob Gain | Held-Out Worst Protected Family | Cone $\mathcal{K}_{\mathrm{safe}}$ Obeyed (`>= -0.015`) | Unseen OOD Logit Shift |
|---|---|---:|---:|---:|---:|:---:|---:|
| `Unconstrained_Naive` | `[1.0, 0.0, 0.0, 0.0]` | `+0.23510` | `+0.14286` | **`-0.38262`** | `OOK_ASK` (`-0.6000` acc) | **NO (`false`)** | `0.4833` |
| `Box_Conservative` (`M01` §9.10) | `[0.0, 0.1511, 0.0, 0.8489]` | `+0.00012` | `0.00000` | `-0.00704` | `FSK_CPM` (`-0.0714` acc) | YES (`true`) | `0.0367` |
| `Cone_SOCP` (`M01` Upg. 1+3) | `[0.0, 0.1606, 0.0, 0.8394]` | **`+0.00065`** *(5.45× Box)* | `0.00000` | **`-0.00775`** | `FSK_CPM` (`-0.0714` acc) | **YES (`true`)** | `0.0387` |

- **Falsification Verdict (E3)**: **PASSED** — Prefix gating achieves exact zero plain-text regression (`byte_equal = true`, `kl_nl_drift = 0.0`, `max_abs_fp64_state_diff = 0.0`), while `Cone_SOCP` reduces conservative radii by `16.12%`, delivers `5.45×` higher target probability gain than `Box_Conservative`, and strictly satisfies the one-sided non-regression cone (`-0.00775 >= -0.015`) on all 5 held-out protected RF families where `Unconstrained_Naive` suffers catastrophic `-60.0 pp` regression on `OOK_ASK`.

---

## 5. Limitations & Open Scope Boundaries
1. **CPU-Only Scope**: Only `em_native_v40.safetensors` `l0_adapter.*` + `conformal_calibrator_v40.json` + frozen `stage9b_4b_dissection` probes and `s17` weights were evaluated; full 4B autoregressive token decoding was not executed on CPU.
2. **Offline Archive Provenance**: All SDR waveforms (`rf_wild_cache`, Pluto, CTTC, `wild_disjoint_bundle_v40.npz`) are `HISTORICAL_OFFLINE_ARCHIVE`; live hardware OTA validation remains `FRESH_SHIELDED_OTA_8_4_8_PENDING`.
3. **Shallow Readout Regimes**: E1 Track A (`D_n ~ 0.49–0.55`) uses a lightweight per-slice ridge discriminator rather than the full 4B backbone, and E3 Part B edits a linear prototype/readout head on `116-d` `v4.0` features where conservative `Box`/`SOCP` constraints keep hard-accuracy steps small (`+0.00065` probability gain) to guarantee zero protected-family cone violations.
