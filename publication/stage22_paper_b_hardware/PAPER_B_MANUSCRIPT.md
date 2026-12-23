# Real-Hardware Offline Replay, Two-Level Anti-Shortcut Auditing, and Physical State Robustness for Phase-Coherent RF Telemetry

**Package Identifier:** `EMFF-S22-PAPER-B-v1` (implementing `EMFF-S20-21-A63-v1` Sections 6–9 and Audit Section 12.1 Paper B)  
**Domain 1 Scope:** `HISTORICAL_OFFLINE_ARCHIVE` | `EVAL_MODE = ARCHIVE_REPLAY` | `IS_BLIND = false` | `FRESH_SHIELDED_OTA_8_4_8_PENDING` | `BLOCKED_NOT_AUTHORIZED_FOR_FRESH_OTA_CLAIMS`  
**Domain 2 Scope:** `EMFF_STAGE20_PAIR_CPU_V1` (Synthetic CPU/FP64 Physical Operator Grid, `3,456` roots, `0.0` GPU CU — **strictly separated from Domain 1**)  
**Resource Accounting:** `ZERO_FABRICATED_JOULES = true` (exclusively wall time, exact billed read counts, and sealed bit widths)

---

## Abstract

Evaluating phase-coherent physical-layer telemetry on real software-defined radio (SDR) corpora is notoriously vulnerable to silent methodological failure: oversampled archive entries get miscounted as independent samples, amplitude-envelope cues masquerade as phase coherence, cross-SNR pooling inflates calibration claims, and unverified common-fault witnesses masquerade as independent state detectors. This paper presents a strictly reproducible, audit-first methodology and empirical benchmark organized into two explicitly separated domains.

In **Domain 1 (Real-Hardware Offline Archive Replay)**, we audit 30 SHA-256-verified public SDR files totaling `4,019,724,575` bytes (`449,680,104` oversampled/filtered complex entries across ADALM-PLUTO 850 MHz and CTTC Ettus USRP X310 433/708/2450 MHz QPSK archives, strictly excluding OFDM with zero fresh shielded over-the-air claims). We establish exact effective statistical units (`9` USRP capture clusters / `2,124` test pairs; `102` Pluto 20-column hardware batches / `2,040` test columns) and introduce a **Two-Level Anti-Shortcut Audit** using `10,000` whole-cluster bootstraps. While a unit-modulus four-segment Wilson-loop holonomy risk estimator $r$ passes Level-1 fixed-window operator-entry invariance identically (`0.500000 / 0.500000` on `ZERO_PHASE`, 95% `RAND_PHASE` CIs covering `0.50`, against `0.9632–0.9955` unstripped amplitude-shortcut positive controls), **literal Level-2 full-receiver auditing catches genuine receiver-level amplitude-to-phase channels fail-closed**: complex least-squares DC estimation injects nonzero $\operatorname{Im}(\widehat{\mathrm{dc}}_0)$ onto real $\sqrt{P}+0i$, demeaned header-correlation gating ($<0.35$) causes `39.03%` SNR-dependent erasures on CTTC (`60.97%` coverage, FER AUROC `0.466238`), and 20-sps RRC envelope dips at Barker-26 transitions create a side-channel on Pluto (SER$\ge 0.05$ AUROC `0.465010 [0.4392, 0.4919]`, FER `0.465642 [0.4340, 0.4972]`, both strictly excluding `0.50`). Stripping complex DC subtraction and amplitude-sensitive gating restores CTTC Level-2 `ZERO_PHASE` to exact **`0.500000 / 0.500000`** (`100.00%` coverage).

Under strict 9-fold cyclic leave-one-capture-out (LOCO) replay on USRP X310, unit-modulus Wilson holonomy $r$ attains pooled `SER >= 0.05` AUROC `0.999171` (float64-tied with radial decoherence $r_{\mathrm{mag}} = 1 - |W_c|$), `FER` AUROC `0.987188`, `5.80×` lower 10-bin calibration ECE than decision-directed EVM (`0.017781` vs `0.103058`), `3.72×` lower Brier score (`0.015909` vs `0.059167`), and a **`+33.42 pp`** within-capture FER AUROC advantage on the real `f708_snr10` beat spur (`0.915398` vs `0.581153`), while transparently documenting single-SNR cross-capture threshold saturation (`66.67%` total triggers). On PlutoSDR calibrated physical stress (`102` batches / `2,040` test columns), $r$ yields `5.08×` lower ECE (`0.002483` vs `0.012603`, whereas data-adaptive quantile-binned `dd_evm` achieves `20.7%` lower Brier score `0.069093` vs `0.087135`) and, under exact per-batch matched-$k$ billing (`k = 474/2,040`), reduces pooled SER to `16.6814%` vs `18.1838% [17.95, 18.42]%` for `RANDOM_WOR_1024` (`-1.5024 pp`, $z = -13.163$, distribution-free Cantelli one-sided $p \le 0.00574$; `10/10` wins on archived boundary batches, exact Wilcoxon $p = 0.001953$), while exposing an honest SER-vs-FER triage trade-off (`+3.02 pp` binary FER vs random WOR) and compact-archive test boundaries. Real USRP X310 LV5 audits further confirm R26 Fréchet bounds on `9/9` captures (pooled $\rho_{\mathrm{pair}} = +0.8289$), R27 2-witness indistinguishability ($\chi^2\,p = 0.5557$) vs 3-witness separation ($p = 0.0115$), common-fault 3-copy rejection (`MODEL_UNKNOWN` even at `100%` agreement), and within-coherence-time (`0.256 ms`) R22 Early/Late reversal under a strict 2-bit `SealedMemoryChannel`.

In **Domain 2 (Strictly Separated Synthetic Physical Operator Grid, Stage 20C)**, across `18` `(g, SNR)` cells × `3` panels (`3,456` roots, `0.0` GPU CU), `F/MF/EM2` reaches `64/64` across all `54/54` cells and `18/18` `C2 CF` cells with `0/64` across `1,080` `POWER0/POWERR/NULL` checks—achieving an honest **`54/54` exact `ceiling_tie`** against `SINGER` and `EDGE` (zero superiority claimed) while cleanly separating from `RAW` (`g = 4.0 rad`, `0/64`, exact McNemar $p = 1.084 \times 10^{-19}$), `LAG1`, `Q4` (`0 dB`), and `B0_phys`, alongside explicit fading and multiscale non-overlap failure boundaries.

---

## 1. Introduction

Machine learning and signal-processing pipelines applied to real-world radio-frequency (RF) IQ archives frequently collapse when subjected to rigorous physical and statistical auditing. Four recurring methodological hazards distort claims about phase-coherent telemetry:

1. **Sample-size inflation from oversampled archive counts.** Raw SDR recordings store oversampled, filter-duplicated, and periodically repeated complex samples. Citing raw complex entry counts (hundreds of millions of numbers) as effective sample size $N$ invalidates variance estimates, confidence intervals, and hypothesis tests whose true independent degrees of freedom are hardware captures or coherent acquisition batches [10].
2. **Hidden amplitude-to-phase shortcuts inside receiver chains.** Even when an operator's entry point mathematically strips amplitude via unit-modulus projection $z \mapsto \exp(i\arg z)$, standard upstream receiver blocks—complex DC offset subtraction, demeaned correlation gates, and pulse-shaping envelope detectors—can convert pure signal power $P_t = |y_t|^2$ into synthetic phase perturbations or SNR-dependent erasure rates. Standard single-level ablation tests applied *after* windowing and equalization miss these receiver-level leaks entirely.
3. **Conflation of cross-regime ranking with within-session calibrated utility.** Pooling multi-SNR captures inflates ROC curves and disguises catastrophic threshold miscalibration when a quantile threshold calibrated on one SNR regime is deployed on another. Even within calibrated regimes, ranking by worst-case risk optimizes continuous symbol-error recovery rather than binary frame-error threshold crossings.
4. **Unverified witness independence and unmodeled error correlation.** Evaluating stateful decision policies (such as sealed-memory Early vs. Late pilot selection) or multi-witness anomaly detectors without accounting for paired-error Fréchet correlation bounds [8] or common-mode faults can overestimate statistical power and fail silently even under `100%` inter-witness agreement.

**Contributions.** Implementing Audit Section 12.1 (Paper B) strictly from archived verified repository artifacts (`research/stage9a/inputs.json`, `research/stage21_realrf_archive/results/stage21_o_results.json`, and `research/stage20_pairformer_cpu/results/stage20c_results.json`) [4], this work makes four concrete contributions:

- **Cryptographically verified offline hardware auditing with honest statistical-unit accounting (Sections 2 & 4):** We reconcile exact manifest provenance (`30/30` files, `4,019,724,575` bytes, `449,680,104` oversampled/filtered complex entries) across public USRP X310 [1], ADALM-PLUTO [2], and excluded OFDM [3] archives against true statistical units (`9` USRP capture clusters / `2,124` test pairs; `102` Pluto 20-column batches / `2,040` test columns), with zero fresh shielded OTA claims and zero fabricated energy metrics.
- **Two-Level Anti-Shortcut Auditing (Sections 3.3 & 4.1 — Headline Methodological Contribution):** We formalize and empirically validate a two-level protocol contrasting fixed-window operator-entry invariance (Level 1) against full raw-IQ receiver-chain invariance (Level 2). We demonstrate that Level 2 catches real receiver-level amplitude-to-phase channels fail-closed on both Ettus USRP X310 and ADALM-PLUTO, and prove on USRP X310 that removing complex DC leakage and amplitude-sensitive gating restores exact `0.500000 / 0.500000` invariance at `100.00%` coverage.
- **Rigorous matched-$k$ billing, triage analysis, and real-USRP LV5 verification (Sections 4.2–4.4):** We contrast historical replay (`O-reproduction`) against strict `O-corrected` 9-fold cyclic LOCO and clustered Pluto evaluation, perform a transparent matched-$k$ statistical audit (including distribution-free Cantelli bounds [7], archived boundary-batch Wilcoxon/sign tests [9], explicit SER-vs-FER triage and Pluto Brier contrasts, and serialization-scope boundaries), and verify R26 Fréchet bounds [8], R27 2-vs-3-witness identifiability and common-fault rejection, and R22 sealed 2-bit Early/Late reversal on real USRP X310 IQ streams.
- **Strictly separated synthetic operator characterization (Section 5):** We characterize the standalone Stage 20C CPU/FP64 physical operator across `3,456` synthetic roots, enforcing explicit separation from Domain 1, reporting `54/54` exact `ceiling_tie` outcomes against `SINGER` [6] and `EDGE` without superiority claims, quantifying cross-derotator phase-error collapse, and mapping explicit single-slot fading and multiscale non-overlap limits.

---

## 2. Hardware Corpus Provenance & Strict Offline Scope (Domain 1)

All Domain 1 experiments execute strictly in offline archive-replay mode:

- `PROVENANCE = "HISTORICAL_OFFLINE_ARCHIVE"`
- `EVAL_MODE = "ARCHIVE_REPLAY"`
- `IS_BLIND = false`
- `FRESH_BENCH_STATUS = "FRESH_SHIELDED_OTA_8_4_8_PENDING"`
- `STAGE21_GATE_STATUS = "BLOCKED_NOT_AUTHORIZED_FOR_FRESH_OTA_CLAIMS"`
- `ZERO_FABRICATED_JOULES = true`

No fresh shielded over-the-air (OTA) bench capture is claimed or implied. Resource accounting is limited strictly to measured wall time, exact billed read counts $k$, and programmatic sealed bit widths.

### 2.1 Cryptographic Manifest & Non-Blind Format Fixtures

Every input file listed in `research/stage9a/inputs.json` (`30/30` files across [1, 2, 3, 4]) passed fail-closed byte-length and SHA-256 verification (`status = "INTAKE_PASSED"`), summarized in Table 1. Archival reconciliation note: the cryptographically summed Stage 9A corpus size is exactly **`4,019,724,575` bytes** across all `30` files (`research/stage9a/inputs.json`), whereas the frozen immutable historical `research/stage21_realrf_archive/README.md` retains an informal `+225`-byte rounded figure (`4,019,724,800` bytes), preserved untouched by repository immutability policy; all `30/30` SHA-256 cryptographic digests match identically. The OFDM dataset entry (`ofdm/ofdm_valset_4_8_sdr.pth`, `27,684,430` bytes) [3] is verified in the manifest and strictly excluded from every time-domain QPSK stream (`zero_ofdm_contamination = true`).

**Table 1:** Domain 1 cryptographic manifest inventory vs. effective statistical units.

| Archive Component | Hardware & Public DOI | Verified Files | Exact Bytes | Raw Complex Entries | Effective Statistical Units (Test) |
| :--- | :--- | :---: | :---: | :---: | :--- |
| **CTTC USRP X310** (`file_1` pre-RRC + `file_2` post-RRC, `config.txt`, `source_QPSK.dat`) [1] | Ettus USRP X310, 433/708/2450 MHz (`doi:10.5281/zenodo.4895133`) | `28` (`18` IQ + `9` cfg + `1` src) | `3,169,277,323` | `396,034,344` (`<c8`: `2 x 198,017,172`) | **`9` capture clusters** (`2,124` test pairs = `236`/cap: `4` non-reused loop pairs × `59` disjoint TX windows; `16` ref + `240` payload sym) |
| **ADALM-PLUTO** (`QPSKlink.mat`) [2] | ADALM-PLUTO / AD9363, 850 MHz (`doi:10.17632/k72b4pnc5g.1`) | `1` | `822,762,822` | `53,645,760` (`[7560, 7096] complex128`) | **`102` 20-col batches** (`2,040` test columns in `[5040, 7080)`; `26` Barker + `100` payload sym) |
| **OFDM Archive** (manifest-verified, excluded) [3] | SDR OFDM v1 (`6f9821d6`) | `1` | `27,684,430` | Excluded (`0` QPSK) | Strictly excluded (`zero_ofdm_contamination = true`) |
| **Total Verified Corpus** | — | **`30 / 30`** | **`4,019,724,575`** | **`449,680,104`** *(not independent $N$)* | **`9` CTTC clusters / `102` Pluto batches** |

### 2.2 Why `449,680,104` Complex Entries Are NOT `449,680,104` Independent Samples

Treating `449,680,104` as a statistical sample size would be a severe error for three structural reasons verified by non-blind format fixtures (`all_passed = true`):

1. **Pre/post-filter duplication and 4-sps correlation (CTTC):** Each of the 9 USRP X310 captures [1] stores both pre-RRC (`file_1.dat`, `198,017,172` `<c8` entries) and post-RRC (`file_2.dat`, `198,017,172` `<c8` entries) copies sampled at `4` samples/symbol (`Fs = 2.0 MHz`, `Fsym = 500 kHz`), sharing a single hardware capture environment, carrier frequency, and local oscillator drift per capture. Non-blind fixtures confirm little-endian `<c8` rejection of `>c8` on `9/9` captures and verify odd bit-alignment (`bit_alignment = 1`) on `f433_snr0_QPSK` and `f433_snr20_QPSK` with declared-to-flipped match ratios in `[1.904, 2.031]` (theoretical `2:1`).
2. **20-sps oversampling, 3-cycle periodicity, and 20-column batching (Pluto):** `pluto/QPSKlink.mat` [2] stores `Rx_data` as `[7560, 7096] complex128` (pre-processed complex floats, explicitly not assumed raw ADC integers) with `20` sps over `3` periodic repetitions of a `126`-symbol frame (`period = 2,520` samples; axis-0 periodic lag-2520 correlation `>= 0.998644`; 16-column fixture Barker correlation `>= 0.989664` and `0.0%` payload SER). Columns occur in coherent 20-column AD9363 hardware batches separated by oscillator step discontinuities.
3. **Cluster-level inference discipline:** Following cluster-robust inference principles [10], all CTTC anti-shortcut bootstrap CIs resample whole capture clusters (`C = 9`), all Pluto bootstrap CIs and matched-$k$ controls respect 20-column hardware batches (`B = 102` test batches), and all CTTC 16-symbol reference slices from `source_QPSK.dat` are explicitly tagged as an `OFFLINE_KNOWN_REFERENCE_ASSUMPTION` rather than a prospective field pilot.

---

## 3. Methodology

### 3.1 Unit-Modulus Four-Segment Wilson-Loop Holonomy & Exact Decomposition

Given equalized or phase-derotated payload symbols $y_{\mathrm{pay}} \in \mathbb{C}^L$ and QPSK hard decisions $\hat{s}_{\mathrm{pay}}$, we strip amplitude at operator entry via pure-angle unit projection
$$u_t = \operatorname{unit}(z_t) = \begin{cases} \exp(i\,\operatorname{atan2}(\operatorname{Im} z_t, \operatorname{Re} z_t)), & |z_t| > 10^{-12}, \\ 0, & \text{otherwise}, \end{cases}$$
forming decision-directed unit residuals $v_{\mathrm{dd}} = \operatorname{unit}(y_{\mathrm{pay}})\,\hat{s}_{\mathrm{pay}}^*$ and blind fourth-power unit vectors $v_{b4} = \exp(i\,4\arg y_{\mathrm{pay}})$. Partitioning a vector into four equal segments $z_0, z_1, z_2, z_3$ (discarding any tail $<4$) and evaluating normalized pairwise coherence $g_{jk} = \langle z_j, z_k\rangle / (\|z_j\|_2 \|z_k\|_2)$ across the four triangles $\mathcal{T} = \{(0,1,2),(0,1,3),(0,2,3),(1,2,3)\}$ defines the gauge-invariant complex lattice Wilson loop $W_c = g_{ij} g_{jk} g_{ki}$ [5] (closely connected to cycle consistency in angular synchronization [6]) and bounded holonomy risk $r_c = |1 - W_c| \in [0, 2]$. Every non-degenerate triangle obeys the exact algebraic decomposition (Eq. (1), verified to max numerical error `6.66e-16` across all `2,124` CTTC test packets):
$$|1 - W_c|^2 = (1 - |W_c|)^2 + 2|W_c|(1 - \cos\Phi_c), \qquad \Phi_c = \arg W_c, \tag{1}$$
separating radial decoherence $r_{\mathrm{mag}} = 1 - |W_c|$ from pure angular holonomy $r_\phi = |1 - W_c / |W_c||$. We average $(r, r_{\mathrm{mag}}, r_\phi)$ across the four triangles and benchmark against decision-directed error vector magnitude (`dd_evm`), blind `b4_r`, `b4_r_phi`, and `pilot_r`.

### 3.2 `O-reproduction` vs. `O-corrected` and Exact Matched-$k$ Billing Controls

To separate historical auditing from strict statistical evaluation, Domain 1 maintains two distinct tables:

- **`O-reproduction` (M2 Historical Replay Ledger):** Cleanly reproduces M2's `1,458`-packet CTTC slice and `560`-frame natural Pluto replay while explicitly recording its known limitations (continuous soft-weight MRC rather than 1-bit sealed memory, adjacent loop reuse $L+1$, and nominal random `k = 292` differing from actual triggered `k = 294`, whereas M2's original report cited `k = 297`).
- **`O-corrected` (`EMFF-S20-21-A63-v1` Section 7):**
  - *CTTC 9-Fold Cyclic LOCO:* Captures are ordered deterministically by `(freq_asc, nominal_snr_asc)` (`0..8`). Fold $c$ tests on capture $c$, calibrates the 80th linear quantile threshold $\tau_c$ on capture $(c+1)\bmod 9$, and fits an 8-bin Jeffreys $\mathrm{Beta}(\tfrac{1}{2}, \tfrac{1}{2})$ posterior probability calibrator (bounded bin edges `[0, 0.05, 0.15, 0.30, 0.50, 0.75, 1.0, 1.5, 2.0]` for $r$; merged equal-frequency quantiles for unbounded `dd_evm`) on the remaining 7 captures. TX slices are strictly disjoint (`fit [0, 200k)`, `calib [210k, 310k)`, `test [334096, 455k)`), and loop pairs are strictly non-reused: `(0,1), (2,3), (4,5), (6,7)`.
  - *Pluto 20-Column Clustered Split:* Columns are split strictly on 20-column batch boundaries: `fit [0, 4000)` (`200` batches), `calib [4020, 5020)` (`50` batches), `test [5040, 7080)` (`102` batches / `2,040` columns). **Natural Unmodified** and **Calibrated Physical Stress** (deterministic 7-condition cycle per batch: `raw_original`, RRC-filtered AWGN at `10, 6, 2, -2 dB`, `cfo=0.020 rad/sym @ 6 dB`, and Copy-1 mid-frame $\pi/2$ phase jump `@ 6 dB`) are kept strictly separated.
  - *Shared Section 8.2 Receiver:* De-meaned header correlation gate (`< 0.35` erases), complex least-squares coarse DC removal $y = h p + \mathrm{dc}_0$, RMS normalization, fourth-power FFT CFO estimation with `PMR >= 12` and $|\hat{\omega}| \le 0.03$ admission backed by a causal 8-packet `int16`-quantized CFO prior (erasing to $r=2.0$, $\mathrm{SER}=1.0$, $\mathrm{FER}=1$ if neither condition holds).
  - *Exact Matched-$k$ Billing Controls:* For every capture/batch group $g$ where `WILSON_REPLAY` triggers $k_g$ secondary reads, we compare five arms at identical billed count $k_g$: `NO_READ` ($k=0$), `WILSON_REPLAY`, `FIXED_FIRST_K` (first $k_g$ items), `RANDOM_WOR_1024` (`1,024` exact without-replacement draws via deterministic contract seeds `order:replay:j`), and `HINDSIGHT_TRUE_GAIN_UPPER_BOUND` (top-$k_g$ true loss reduction, explicitly labeled offline hindsight upper bound only).

### 3.3 Two-Level Anti-Shortcut Auditing (Section 8.2)

For any complex vector $x$, we define canonical pointwise power $P_t = \min(x_{r,t}^2, x_{i,t}^2) + \max(x_{r,t}^2, x_{i,t}^2)$ (with $-0.0 \mapsto +0.0$), which is bitwise invariant under all $C_4$ rotations $x \mapsto i^k x$. From $P$ alone we construct two phase-destroyed controls:
$$\text{ZERO\_PHASE}(x) = \sqrt{P} + 0i, \qquad \text{RAND\_PHASE}(x) = \sqrt{P}\exp(i\psi_t),$$
where $\psi_t \sim \mathrm{Unif}(-\pi,\pi)$ is seeded cryptographically from the exact byte serialization of canonical $P$ (so equal-power $C_4$ twins receive bit-identical $\psi_t$). Auditing proceeds at two distinct levels using exact tie-aware Mann–Whitney AUROC (ties `= 0.5`) and `10,000` equal-weight whole-cluster bootstrap replicates [10]:

- **Level 1 (Fixed-Window Operator Entry):** Apply `ZERO_PHASE` / `RAND_PHASE` to the common payload window immediately before unit-modulus Wilson-loop scoring. A valid phase operator must achieve exact `0.500000` on `ZERO_PHASE` and a 95% cluster-bootstrap CI covering `0.50` on `RAND_PHASE`, while an unstripped positive control (`wilson_4seg_metrics(ZERO_PHASE)` without `unit_project`) confirms that raw amplitude carries strong predictive signal.
- **Level 2 (Full Raw-IQ Receiver Chain):** Apply `ZERO_PHASE` / `RAND_PHASE` to the **raw received IQ** *before* timing search, header correlation gating, coarse DC subtraction, RMS normalization, CFO/PMR estimation, and erasure handling. Any departure from exact `0.500000` on `ZERO_PHASE` triggers a **fail-closed** rejection (`level2_pass = false`), exposing receiver-level amplitude-to-phase or amplitude-to-erasure side-channels that Level 1 cannot detect.

---

## 4. Real-Hardware Offline Archive Results (Domain 1)

### 4.1 Headline Contribution: Two-Level Anti-Shortcut Audit Exposes Receiver-Level Leakage

Figure 1 and Table 2 summarize the `10,000`-replicate whole-cluster bootstrap audit across all four real-hardware corpus × target pairs:

**Table 2:** Two-Level Anti-Shortcut Audit (`10,000` whole-cluster bootstraps [10], tie-aware AUROC at 6-dp precision, effective coverage at 2-dp precision).

| Corpus & Target (Cluster Unit) | L1 `ZERO_PHASE` (`dd / b4`) | L1 `RAND_PHASE` (95% CI) | L1 Amp Shortcut Check | L2 Literal sec. 8.2 `ZERO_PHASE` (95% CI, Cov.) | L2 Phase-Pure Diagnostic (`dd / b4`, Cov.) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **CTTC `SER>=0.05`** (`9` caps) | **`0.500000 / 0.500000`** (PASS) | `0.491480 [0.4726, 0.5098]` (PASS) | `0.995501` | `0.502443 [0.4338, 0.5437]`, `60.97%` (**FAIL-CLOSED**) | **`0.500000 / 0.500000`**, `100.00%` (**PASS**) |
| **CTTC `FER`** (`9` caps) | **`0.500000 / 0.500000`** (PASS) | `0.506079 [0.4859, 0.5269]` (PASS) | `0.980057` | `0.466238 [0.4094, 0.5146]`, `60.97%` (**FAIL-CLOSED**) | **`0.500000 / 0.500000`**, `100.00%` (**PASS**) |
| **Pluto Stress `SER>=0.05`** (`102` b.) | **`0.500000 / 0.500000`** (PASS) | `0.501552 [0.4771, 0.5264]` (PASS) | `0.963173` | `0.465010 [0.4392, 0.4919]`, `100.00%` (**FAIL-CLOSED**) | *(20-sps RRC Barker-26 envelope side-channel)* |
| **Pluto Stress `FER`** (`102` b.) | **`0.500000 / 0.500000`** (PASS) | `0.499952 [0.4746, 0.5246]` (PASS) | `0.983845` | `0.465642 [0.4340, 0.4972]`, `100.00%` (**FAIL-CLOSED**) | *(20-sps RRC Barker-26 envelope side-channel)* |

Why this matters methodologically:
- **Level 1 alone would have issued a false "clean" certificate.** At operator entry, unit-modulus projection strips amplitude identically (`0.500000` everywhere), even though raw amplitude alone predicts `SER >= 0.05` and `FER` at `0.963173–0.995501` AUROC when unstripped.
- **Literal Level 2 catches two genuine physical receiver leaks:**
  1. *Complex least-squares DC leakage + demeaned header gating (CTTC):* Fitting $y = h p + \mathrm{dc}_0$ over a complex QPSK header $p$ when $y = \sqrt{P} + 0i$ is purely real yields nonzero $\operatorname{Im}(\widehat{\mathrm{dc}}_0) \propto \text{envelope variation}$. Subtracting $\widehat{\mathrm{dc}}_0$ manufactures an amplitude-dependent synthetic imaginary component, while the `< 0.35` demeaned header-correlation gate erases `39.03%` of packets in an SNR-dependent manner (`60.97%` coverage), shifting `ZERO_PHASE` FER AUROC away from `0.50` to `0.466238`.
  2. *Oversampled RRC envelope timing channel (Pluto):* At `20` sps, root-raised-cosine pulse shaping produces characteristic zero-crossing envelope dips at Barker-26 symbol sign reversals; running timing search and complex DC fit on $\sqrt{P}+0i$ induces a statistically significant shift away from `0.50` (`0.465010 [0.4392, 0.4919]` and `0.465642 [0.4340, 0.4972]`, both 95% CIs strictly excluding `0.50`).
- **Root-cause verification & fix (CTTC):** Disabling complex DC subtraction, removing the amplitude-sensitive header gate, and using unit-modulus fourth-power CFO restores CTTC Level-2 `ZERO_PHASE` to exact **`0.500000 / 0.500000`** with **`100.00%` effective coverage** (`two_level_phase_pure_certified = true`).
- **Digital $C_4$ Equal-Power Twins & 5-Page Jump Stars:** On both real CTTC `f2450_snr20` (`59` twins, `29` 5-page stars) and Pluto Copy-1/Copy-2 (`64` twins, `32` 5-page stars), `FULL` achieves `100%` strict accuracy (`59/59`, `29/29`; `64/64`, `32/32`; directional AUROC `1.0`), whereas both `ZERO_PHASE` and canonical-$P$-seeded `RAND_PHASE` produce `100%` byte-identical twins, `0/N` strict passes across `B1`, `ABST`, and `B2` jump stars, and exact `0.500000` directional AUROC.

![Figure 1: Two-level anti-shortcut audit on real-hardware offline archives](figures/fig1_level2_antishortcut_audit.png)

### 4.2 CTTC USRP X310: `O-reproduction`, `O-corrected` LOCO, Beat Spur & Threshold Saturation

In `O-reproduction` (`1,458` test packets), historical replay yields `SER_p1 = 0.181507`, `SER >= 0.05` `dd_unit` AUROC `0.999764` (vs `dd_evm 0.981639`), `f708_snr10` FER AUROC `0.890557` vs `dd_evm 0.525120`, and unstripped amplitude shortcut `0.975315` vs `0.500000` (`pow0_b4_unit`), while confirming Stage 21-O `O-reproduction`'s `k = 294` vs nominal random `k = 292` discrepancy (vs M2's original `k = 297`).

Under strict `O-corrected` 9-fold cyclic LOCO (`2,124` test pairs across `9` captures, `86.35%` effective coverage because `f708_snr0` at `-3.2 dB` fails closed at `0.0%` coverage and `f2450_snr0` at `77.12%`), Table 3 and Figure 2 (Panels A–B) compare all risk scores across CTTC and Pluto Stress:

**Table 3:** Domain 1 `O-corrected` CTTC 9-fold cyclic LOCO (`2,124` pairs) and Pluto Calibrated Stress (`2,040` cols) score comparison. Bold marks the exact best value in each column (both `r` and `r_mag` are bolded wherever float64-tied; `b4_r_phi` was not evaluated on Pluto Stress in Stage 21-O).

| Score | CTTC `SER>=0.05` | CTTC `FER` | CTTC `ECE` | CTTC `Brier` | `f708_snr10` `FER` | Pluto `SER>=0.05` | Pluto `ECE` | Pluto `Brier` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `r` (`dd_unit`, primary) | **`0.999171`** | **`0.987188`** | **`0.017781`** | **`0.015909`** | **`0.915398`** | `0.973132` | **`0.002483`** | `0.087135` |
| `r_mag` (radial) | **`0.999171`** | `0.987186` | **`0.017781`** | **`0.015909`** | **`0.915398`** | **`0.973135`** | `0.002714` | `0.087136` |
| `r_phi` (angular) | `0.987575` | `0.976340` | `0.238613` | `0.193024` | `0.815957` | `0.926291` | `0.010001` | `0.232453` |
| `b4_r` (blind 4th) | `0.993835` | `0.980438` | `0.166974` | `0.125853` | `0.840167` | `0.926870` | `0.009065` | `0.153519` |
| `b4_r_phi` (blind ang.) | `0.990386` | `0.975383` | `0.024605` | `0.036910` | `0.747104` | — | — | — |
| `pilot_r` (ref/Barker) | `0.982334` | `0.936998` | `0.048632` | `0.046418` | `0.491865` | `0.941044` | `0.010428` | `0.089962` |
| `dd_evm` (baseline) | `0.986271` | `0.983911` | `0.103058` | `0.059167` | `0.581153` | `0.963726` | `0.012603` | **`0.069093`** |

Key verified CTTC findings:
- **Calibration advantage:** With identical 8-bin $\mathrm{Beta}(\tfrac{1}{2},\tfrac{1}{2})$ fit-split calibration, $r$ (tied at float64 precision with $r_{\mathrm{mag}}$) achieves **`5.80×` lower 10-bin ECE** (`0.017781` vs `0.103058`; blind `b4_r_phi` achieves the 2nd-best CTTC ECE at `0.024605`) and **`3.72×` lower Brier score** (`0.015909` vs `0.059167`) than `dd_evm`. Per-frequency `SER >= 0.05` AUROC for $r$ is `0.998660` (`433 MHz`), `0.997636` (`708 MHz`), and `1.000000` (`2450 MHz`).
- **Within-capture beat-spur advantage (`f708_snr10`, fold 4, `n = 236`):** On the real USRP X310 `708 MHz` spur capture (`SER_p1 = 0.031568`, `FER_p1 = 0.834746`, `y(SER>=0.05) = 0.194915`), $r$ (tied with $r_{\mathrm{mag}}$) beats `dd_evm` by **`+33.42 pp` on FER AUROC** (`0.915398` vs `0.581153`) and **`+19.37 pp` on `SER >= 0.05` AUROC** (`0.967506` vs `0.773799`), while 16-symbol `pilot_r` sits at chance (`0.491865` FER) because a short header misses intra-packet beat phase modulation.
- **Mechanistic Role of Radial vs. Angular Holonomy (Eq. (1)):** On these real single-antenna QPSK captures, the channel is quasi-collinear (rank-1 fading dominated by scalar SNR and intra-packet beat amplitude), so radial decoherence $r_{\mathrm{mag}} = 1 - |W_c|$ captures virtually all empirical discrimination and ties `r` to float64 precision on CTTC (and edges `r` by `3e-6` on Pluto Stress `SER >= 0.05`: `0.973135` vs `0.973132`). By contrast, the angular holonomy defect $\Phi_c$ is specifically activated under non-collinear multi-branch interference and gauge defects, as independently verified in Stage 20C Suite 2 (`|1 - W| = 1.4142` on edge `(0,1)*i`) and Lean Theorem `20-H` (non-collinear `1 + i` Wilson-loop witness).
- **Honest Cross-Capture Single-SNR Calibration Saturation Finding:** Under cyclic `calib = (c+1)%9` ordered `(freq_asc, snr_asc)`, every `snr0` and `snr10` capture is calibrated against a higher-SNR capture (`tau_c` in `[0.0139, 0.2446]`), triggering `236/236` (`100%`) reads on all 6 `snr0/snr10` captures; conversely, every `snr20` capture is calibrated against an `snr0` capture (`tau_c` in `[0.4154, 2.0000]`), triggering `0/236` (`0%`) reads on all 3 `snr20` captures. Total billed reads saturate at `k = 1,416 / 2,124` (`66.67%`), making all four exact per-capture matched-$k$ arms (`WILSON_REPLAY`, `FIXED_FIRST_K`, `RANDOM_WOR_1024`, `HINDSIGHT`) numerically identical (`SER = 0.134212`, `FER = 0.366290` vs `NO_READ SER = 0.173982`, `FER = 0.480697`). This explicitly proves that cross-SNR pooled AUROC cannot substitute for within-regime threshold calibration.

### 4.3 PlutoSDR Natural vs. Calibrated Stress & Matched-$k$ Statistical Audit

Natural unmodified Pluto (`102` test batches, `2,040` columns) exhibits `100.00%` coverage, `0.00%` SER, and `0.00%` FER; accordingly, `SER >= 0.05` and `FER` AUROCs are strictly **`"NA"`** (a separate top-25% EVM diagnostic yields `0.725489` and is never conflated with frame-error detection).

On the strictly separated **Calibrated Physical Stress** split (`102` test batches / `2,040` columns, `100.00%` coverage, `SER_p1 = 0.200696`, `FER_p1 = 0.758333`, `y05 = 0.632843`, `calib q80 tau = 0.417719`; Table 3), `r_mag` attains the highest `SER >= 0.05` AUROC (`0.973135`, ahead of `r = 0.973132` and `dd_evm = 0.963726`), `r` attains the highest `FER` AUROC (`0.988115` vs `r_mag = 0.988110` and `dd_evm = 0.983811`) and **`5.08×` lower 10-bin ECE** (`0.002483` vs `0.012603`). **Honest Pluto Stress Brier Disclosure:** Conversely, `dd_evm` achieves a `20.7%` lower Pluto Stress Brier score (`0.069093` vs `r = 0.087135`) despite `5.08×` worse 10-bin ECE. By the Brier reliability–resolution decomposition, because `dd_evm` fits data-adaptive equal-frequency quantile bins directly on the stationary in-distribution Pluto Stress `fit` split (`n = 4,000`), it concentrates finer probability resolution across Pluto's steep transition zone (`y05 = 0.6328`), whereas `r` uses fixed physical bin edges `[0, 0.05, 0.15, 0.30, 0.50, 0.75, 1.0, 1.5, 2.0]` that prioritize cross-regime calibration reliability over within-regime sharpness.

Table 4 and Figure 2 (Panel C) report the exact per-batch matched-$k$ billing audit on Pluto Calibrated Stress:

**Table 4:** Pluto Calibrated Stress exact per-batch matched-$k$ 5-arm billing audit (`102` hardware batches / `2,040` columns, $k = 474$ billed reads).

| Pluto Stress Matched-$k$ Arm (`102` batches / `2,040` cols) | Billed Reads $k$ | Trigger Rate | Pooled SER | $\Delta$ SER vs `WILSON` | Pooled FER | Pooled `y(SER>=0.05)` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `NO_READ` | `0` | `0.00%` | `0.200696` | `+3.3882 pp` | `0.758333` | `0.632843` |
| `FIXED_FIRST_K` | `474` | `23.24%` | `0.186799` | `+1.9985 pp` | `0.726471` | `0.596078` |
| `RANDOM_WOR_1024` (mean `[q025, q975]`) | `474` | `23.24%` | `0.181838` `[0.1795, 0.1842]` | `+1.5024 pp` | `0.727618` `[0.7211, 0.7338]` | `0.595775` `[0.5887, 0.6025]` |
| **`WILSON_REPLAY`** | **`474`** | **`23.24%`** | **`0.166814`** | **`0.0000 pp`** | `0.757843` | `0.629412` |
| `HINDSIGHT_TRUE_GAIN_UPPER_BOUND` *(offline ref)* | `474` | `23.24%` | `0.144157` | `-2.2657 pp` | `0.629412` | `0.478431` |

**Matched-$k$ Significance Audit & Archive Serialization Scope:**
1. **Aggregate 102-Batch SER Separation (Directly Verifiable from Archived Moments):** `WILSON_REPLAY` captures **`59.93%`** of the full hindsight SER gain (`3.3882 / 5.6539 pp`, vs `33.35%` for `RANDOM_WOR_1024`), sitting `-1.5024 pp` ($z = -13.1629$, `11.14 sigma` below empirical `q025 = 0.179533`) below the 1,024-draw matched-$k$ WOR null (`std = 0.001141`). Directly from $(\mu_{\mathrm{WOR}}, \sigma_{\mathrm{WOR}})$ without any distributional assumption, the one-sided **Cantelli inequality** [7] certifies $P(\mathrm{SER}_{\mathrm{WOR}} \le \mathrm{SER}_{\mathrm{WILSON}}) \le (1 + z^2)^{-1} \approx 0.0057384545 \le 0.005739 \le \mathbf{0.00574}$ (strict ceiling upper bound matching `verified_paper_b_tables.json` and Figure 2C; under parametric CLT over `102` independent batch hypergeometrics, two-sided $p = 1.43 \times 10^{-39}$; discrete 1,024-draw Monte Carlo resolution floor is $1/1025 = 9.76 \times 10^{-4}$).
2. **Archived 10-Batch Boundary Cluster Tests (Directly Verifiable Non-Parametric Tests):** Across all `10` per-batch ledger rows serialized in `stage21_o_results.json` (first 5 batches `5040..5140` + last 5 batches `6980..7080`), `WILSON_REPLAY` reduces SER in **`10 / 10`** batches relative to `RANDOM_WOR_1024` (mean `+1.601 pp`, SD `1.048 pp`, 95% $t$-CI `[+0.851, +2.351] pp`, min `+0.211 pp`, max `+3.772 pp`; exact two-sided sign test $p = 0.001953$, exact Wilcoxon signed-rank test [9] $W = 0, p = 0.001953$, paired $t_9 = 4.830, p = 0.000934$) and in **`10 / 10`** batches relative to `FIXED_FIRST_K` (mean `+2.480 pp`, exact Wilcoxon $p = 0.001953$, paired $t_9 = 4.619, p = 0.001256$).
3. **Explicit Honest SER-vs-FER Triage Finding:** On the exact same `k = 474` reads, `WILSON_REPLAY` underperforms `RANDOM_WOR_1024` on binary `FER` (`+3.0226 pp` higher) and binary `y(SER>=0.05)` (`+3.3637 pp` higher). The physical mechanism is straightforward triage economics: thresholding at the top-20% tail (`q80 = 0.4177`) routes reads to the severest `-2 dB` frames, maximizing continuous symbol recovery while leaving those frames above binary `FER = 1` even after 2-copy MRC; random selection allocates reads to borderline `2–6 dB` frames where a 3 dB MRC gain crosses the binary zero-error boundary. Optimizing binary FER therefore requires expected *marginal-gain (uplift)* targeting rather than monotone risk-tail ranking.
4. **Explicit Archive-Structure Limitation:** Because `stage21_o_results.json` stores compact WOR summary moments (`mean`, `std`, `q025`, `q975`) and 10 boundary batches rather than the full 1,024-element raw draw vector and all 102 per-batch rows, exact raw-draw empirical tail rank counting $(c+1)/1025$ and a full 102-cluster paired Wilcoxon test cannot be audited from the JSON alone without local SDR re-execution or expanded schema serialization.

![Figure 2: Real-hardware offline replay: beat-spur ranking, calibration ECE, and Pluto matched-k audit](figures/fig2_cttc_pluto_hardware_replay.png)

### 4.4 Real Ettus USRP X310 LV5 Verification (R26 Fréchet, R27 Witnesses, R22 Sealed Reversal)

Figure 3 summarizes real USRP X310 LV5 verification across all three Section 9 protocols:

1. **R26 Fréchet Paired-Error Bounds & Sample-Size Certificates:** Using Fréchet marginal bounds [8] for the $A=0.8$ Gaussian operating points (`d = 0.15`: `r_early = 0.149975`, `r_late = 0.212251`, $\Delta = 0.062277$, $Q_{\max} = 0.362226$, $d^* = 0.366428$; `d = 0.50`: `r_early = 0.250687`, `r_late = 0.212251`, $\Delta = 0.038435$, $Q_{\max} = 0.462938$), we re-verified Bernstein–Hoeffding certificates `N = 2,703 / 8,689` ($\alpha = 1/40$, exact Fréchet McNemar minimums `1,005 / 3,339`) and `N = 3,630 / 11,746` ($\alpha = 1/600$, exact minimums `1,681 / 5,614`), all achieving exact Fréchet interval infimum power $\ge 0.99926$ (and confirming `8` sessions × `64` roots `= 512` is insufficient for R22). On real USRP X310 paired loop frames (`900` pairs across `9` captures), **all `9/9` captures satisfy $\Delta \le q_{\mathrm{emp}} \le Q_{\max}$** with strong positive pooled error correlation ($\rho_{\mathrm{pair}} = +0.8289$, $q_{\mathrm{emp}} = 0.0844 \in [0.0133, 0.8778]$, unit-modulus `ZERO_PHASE` AUROC `= 0.500000`).
2. **R27 2-Witness Indistinguishability, 3-Witness Separation & Common-Fault Falsification:** Exact rational analysis confirms that World L ($d=0.15, a=13/40, k=1/2$) and World H ($d=0.50, a=0.4-\sqrt{51}/40, k=\sqrt{51}/20$) induce the identical 2-witness law `(307, 333, 333, 627)/1600` (`max diff = 5.55e-17`) and remain indistinguishable under all 16 Boolean post-processings $F(W_1, W_2)$ (`max TV = 5.55e-17`), whereas 3-witness third central moments $B_L = 357/32000$ vs $B_H = 0$ uniquely invert $d$. On real USRP X310 (`f2450_snr20` clean vs `f708_snr10` spur, `n = 2,400`/world), 2-witness contingency tables (`[490, 495, 489, 926]` vs `[465, 529, 499, 907]`) are statistically indistinguishable ($\chi^2 = 2.082$, **$p = 0.5557$**, Fisher $p_{11} = 0.3856$), while 3-witness tables separate cleanly ($\chi^2 = 18.102$, **$p = 0.0115$**, recovered $\hat{d}_L = 0.1636$ vs $\hat{d}_H = 0.6386$). Crucially, duplicating a single faulty witness (`Bern(0.15)` independent of true `d = 0.50`) achieves **`100.0%` 3-way agreement** and fools naive moment inversion into returning $\hat{d}_{\mathrm{naive}} = 0.1485$, yet our Clopper–Pearson 25-box conditional-independence gate **rejects it fail-closed as `MODEL_UNKNOWN`** even if external chain certification is falsely asserted. Weak-signal matched-SNR (`f2450_snr10` vs `f708_snr10`) likewise fails closed as `MODEL_UNKNOWN` due to negative covariance ($c_{13} = -0.0049$).
3. **R22 Within-Coherence-Time (`0.256 ms`) Early/Late Reversal under Strict 2-Bit `SealedMemoryChannel`:** Enforcing programmatic rejection of any floating/complex soft-sample reuse across the memory seal (`160` episodes × `112` payload symbols × `2` bits `= 35,840` sealed bits per operating point), real USRP X310 packets show crisp policy reversal as reset probability $d$ increases:
   - `f433_snr0`: `d = 0.00` $\to$ `EARLY_PILOT` wins (`6.52%` vs `11.00%` SER, `+4.48 pp`); `d = 0.15` $\to$ `LATE_PILOT` wins (`12.58%` vs `11.00%`, `-1.58 pp`); `d = 0.50` $\to$ `LATE_PILOT` wins decisively (`26.93%` vs `11.00%`, `-15.93 pp`).
   - `f708_snr10`: `d = 0.00` $\to$ `EARLY_PILOT` wins (`0.62%` vs `0.73%`, `+0.11 pp`); `d = 0.50` $\to$ `LATE_PILOT` wins decisively (`26.00%` vs `0.73%`, `-25.27 pp`).

![Figure 3: Real Ettus USRP X310 LV5 verification: R22 sealed reversal, R27 witness identifiability, and R26 Fréchet bounds](figures/fig3_usrp_lv5_early_late_and_r27.png)

---

## 5. Strictly Separated Synthetic Physical Operator Domain (Domain 2: Stage 20C)

> **Domain Separation Boundary:** `EMFF_STAGE20_PAIR_CPU_V1` (`research/stage20_pairformer_cpu/results/stage20c_results.json`) [4] is a **strictly synthetic CPU/FP64 physical operator stress test** (`3,456` roots, `0.0` GPU CU, `verdict = C_READY`, `680.65 s` wall time, `32.21 MiB` peak traced memory, single-thread latency `p50 = 35.21 ms/page`, `p95 = 40.28 ms/page`). It is **never conflated** with Domain 1 real hardware archives and does **not** constitute end-to-end hardware EM-Pairformer or LLM validation.

### 5.1 18-Grid Phase Diagram: Exact `ceiling_tie` Honesty & Cross-Derotator Separation

Across all `18` grid cells ($g \in \{0.0, 0.25, 0.5, 1.0, 2.0, 4.0\}\text{ rad}$ × $\mathrm{SNR} \in \{0, 10, 20\}\text{ dB}$) and all `3` panels (`C1`, `CAB`, `C2`; `54` cell×panel combinations, `64` roots each = `3,456` roots, dual independent oracles verified `3,456/3,456`; Figure 4, Panels (A)–(B)):

- **Exact `54/54` `ceiling_tie` (`EM2` vs `SINGER` vs `EDGE`):** Under full-page localization (`F`) and matched-filter (`MF`) derotation, `F/MF/EM2`, angular-synchronization baseline `F/MF/SINGER` [6], and `F/MF/EDGE` all achieve **`64/64`** on every one of the `54/54` `(grid, panel)` cells and all `18/18` `C2 CF` counterfactual cells (both discrete and continuous star readouts), matching known-window `K/MF/EM2` (`64/64`) everywhere. Every paired McNemar table is `[0, 0, 0, 64]` ($p = 1.0$, `net_diff = 0`). **No superiority of `EM2` over `SINGER` or `EDGE` is claimed on this grid.**
- **Zero-leakage controls (`1,080 / 1,080` exact zero checks):** End-to-end from raw IQ, `POWER0`, `POWERR`, and `NULL` yield strict **`0/64`** across all `18` grids × `3` panels × `4` arms (including `main_disc`, `main_cont`, and `cf` on `C2`), with `64/64` bit-identical twin inputs on every cell. `F/MF/LOOP_ONLY` abstains cleanly (`0/64`) on all gauge-unidentifiable directional queries.
- **Sharp Cross-Derotator & Baseline Separation (Exact Two-Sided McNemar $p = 2^{-63} = 1.084 \times 10^{-19}$):**
  - `RAW` collapses completely on `C2` at $g = 4.0\text{ rad}$ (`0/64` at `0, 10, 20 dB`, $p = 1.084 \times 10^{-19}$ vs `MF`): because half-window centers sit at $\tau = \pm 128$, uncompensated linear CFO drift induces an exact $\pm g/4 = \pm 1.00\text{ rad} > \pi/4$ phase bias on `h0`/`h1` (mean `h0` error scales linearly from `0.0049` to `1.0002 rad` at `20 dB`), inverting all four cross-CFO edges. Meanwhile `MF` holds mean `h0` phase error flat across $g \in [0, 4]$ (`0.0405–0.0482 rad` at `0 dB`, `0.0120–0.0139 rad` at `10 dB`, `0.0038–0.0042 rad` at `20 dB`).
  - `LAG1` fails across all `36/36` `C1`/`C2` cells (`0/64`) because 1-sps white QPSK has zero lag-1 expectation.
  - `Q4` collapses across all `12/12` `C1`/`C2` cells at `0 dB` (`0/64`, only `1–3/64` on `CAB`) due to fourth-power noise amplification, recovering `64/64` at `10` and `20 dB`.
  - Non-competing reference `B0_phys` collapses across all `18/18` `0 dB` cells (`0/64`, noise blocks exceed its `0.50` power threshold) and all `3/3` `C2, g = 4.0 rad` cells (`0/64`, $p = 1.084 \times 10^{-19}$).

### 5.2 Mandatory Negative Suites (Suites 1–4) & Honest Stress Boundaries (Suite 5)

Table 5 and Figure 4 (Panel (C)) detail all mandatory negative suites, stress limits, and numerical invariance checks:

**Table 5:** Stage 20C Mandatory Negative Suites (Suites 1–4), Honest Stress Boundaries (Suite 5, no pass gate), and Numerical Invariance / Frozen BF16 Host Adapter Audit (`n = 64` per case).

| Suite / Audit (`n = 64`/case) | Verified Quantitative Outcome | Verdict |
| :--- | :--- | :---: |
| **Suite 1 (Algebra & Gauge)** | Rank-1 `|W-1| <= 7.57e-17`; $C_4$ gauge diff `0.0`; tree fix err `6.02e-36`; tree `NO_CYCLE` `64/64`; `h1` jump & orientation-flip identical `LOOP_ONLY` inputs `64/64` | PASS |
| **Suite 2 (Edge Defect `(0,1)*i`)** | Non-IQ edge-space control: affected `|1-W| = 1.4142`, unaffected `0.0`; paired `LOOP_ONLY` detection `64/64` | PASS |
| **Suite 3 (Abstention)** | `all_zero` `0/64`; `pure_noise` (`0, 10 dB`) `0` valid edges; `missing_node`, `independent_pilots`, `wrong_clock_1slip`, `cab_decoy`, `disjoint_two_components` all `64/64` exact abstention | PASS |
| **Suite 4 (CFO Alias / Clock / Twin)** | Common CFO `0.15pi, 0.35pi, 1.05pi`: `64/64` refused under $|\nu|>0.05$ contract (alias hidden on 128-aligned, exposed `0/64` naive on `+i`-shifted); local diff `1.15pi`: wrapped `7.99e-5` vs unwrapped `2pi`, `64/64` refused; free-running clock (`g=4`): `UNIDENTIFIABLE`; twin-emitter swap: `max_obs_diff = 0.0`, `0/64` | PASS |
| **Suite 5 (Honest Stress Map — No Pass Gate)** | `gap=0, 1`: `F/MF/EM2 = 64/64` vs `B0_phys = 0/64`; **`single_slot_fading` (`amp in [0.25, 0.60]`)**: `F/MF/EM2 = 0/64` (`0` false accepts — explicit $\psi \ge 0.20 \max\psi$ gate rejects heavily faded slot) vs `K/MF/EM2 = 64/64`; **multiscale bank (`W in {256, 384, 512, 768}`)**: `half_overlap` exact scale+loc `42, 49, 36, 58 / 64`, **`nonoverlap` degrades to `20, 20, 15, 20 / 64`** (flat normalized score across equal-amplitude non-overlapping scales), with **`0` pair-(2,3) false accepts throughout** | STRESS BOUNDARY |
| **Invariance, Autograd & Frozen BF16 Host Adapter** | `0` discrete branch changes (`FP64`/`FP32`); `Z_f64` diff `1.08e-8`; `Z_f32` diff `5.36e-7`; Parseval `1.11e-15`; fixed-branch FP64 autograd nonzero `64/64`; `Stage20CHostAdapter` (`Z[1,12,307] -> X[1,12,2560]` BF16, `0` trainable params, `qop_ortho = 5.36e-7`, BF16 recovery `1.18e-3`, `POWER0/POWERR/NULL` `16/16` byte-identical, `-0.0` count `0`) | PASS |

![Figure 4: Synthetic Stage 20C physical operator phase diagram: (A) C2 strict joint pass heatmaps (/64), (B) MF vs RAW linear g/4 phase-error scaling, and (C) Suite 5 honest stress boundaries](figures/fig4_stage20c_synthetic_phase_diagram.png)

---

## 6. Discussion, Threat Model & Explicit Non-Claims

### 6.1 Threat Model for RF Phase-Coherence Auditing

Our two-level protocol addresses four concrete failure and shortcut modes in RF telemetry evaluation:

1. **Amplitude-to-phase transducer leakage:** Non-unitary preprocessing blocks (complex DC least squares, amplitude-coupled correlators, oversampled RRC envelope timing search) convert pure envelope energy into synthetic phase cues or SNR-stratified erasures. Auditing raw-IQ `ZERO_PHASE` end-to-end (Level 2) is essential whenever any preprocessing step sits upstream of the phase operator.
2. **Cluster confounding and cross-SNR pooling:** Reporting pooled ROC curves without capture/batch-clustered CIs [10] or within-capture breakdowns masks both variance underestimation and single-SNR calibration saturation (as demonstrated by CTTC's `66.67%` saturation).
3. **Metric-objective mismatch in budgeted telemetry:** Monotone risk-tail triggering (`WILSON_REPLAY` on Pluto) wins decisively on continuous SER (`-1.5024 pp`, `59.93%` hindsight capture) yet loses on binary FER (`+3.02 pp`) because binary utility depends on marginal uplift rather than raw severity; likewise, fixed physical bins excel at cross-regime calibration ECE while adaptive quantile bins (`dd_evm`) can achieve lower within-regime Brier sharpness.
4. **Common-mode witness collapse:** Correlated or duplicated faulty detectors can achieve `100%` mutual agreement while producing arbitrarily biased state estimates ($\hat{d}_{\mathrm{naive}} = 0.1485$ for true $d = 0.50$). Requiring external independent failure-chain certification *and* Clopper–Pearson conditional-independence box intersection provides fail-closed protection.

### 6.2 Explicit Non-Claims

To preserve strict scientific provenance, Paper B makes **none** of the following claims:

- **No fresh shielded OTA bench claim:** Domain 1 is strictly `HISTORICAL_OFFLINE_ARCHIVE` (`ARCHIVE_REPLAY`, `IS_BLIND = false`, `FRESH_SHIELDED_OTA_8_4_8_PENDING`, `BLOCKED_NOT_AUTHORIZED_FOR_FRESH_OTA_CLAIMS`).
- **No hardware end-to-end EM-Pairformer or LLM claim:** Domain 1 (real SDR offline replay) and Domain 2 (Stage 20C synthetic CPU physical operator) are strictly separated; neither constitutes end-to-end LLM or hardware-in-the-loop EM-Pairformer validation.
- **No superiority over `SINGER` or `EDGE`:** On the Stage 20C synthetic grid, `F/MF/EM2`, `F/MF/SINGER` [6], and `F/MF/EDGE` tie at the `64/64` ceiling on `54/54` cells (`ceiling_tie`, $p = 1.0$).
- **No fabricated energy or Joule figures:** `ZERO_FABRICATED_JOULES = true`; no power-meter or synthetic Joule savings (such as unmeasured percentage energy reductions) are claimed.
- **No full 102-cluster paired test beyond serialized archive scope:** Pluto matched-$k$ non-parametric cluster tests are reported strictly on the `10` archived boundary batches [9] alongside aggregate 102-batch WOR moments (Cantelli $p \le 0.00574$ [7]), with the missing 92 interior batch rows and raw 1,024-draw vector explicitly disclosed.

---

## 7. Reproducibility

All statistics, tables, and figures in this manuscript are deterministically reproduced from archived repository JSON artifacts [4] without requiring the 4 GB raw SDR binary cache:

```bash
python -B publication/stage22_paper_b_hardware/verify_paper_b_stats.py
python -B publication/stage22_paper_b_hardware/generate_paper_b_figures.py
python -B -m unittest -v publication.stage22_paper_b_hardware.tests.test_paper_b_integrity
```

## References

1. CTTC Ettus USRP X310 QPSK Real-Hardware Capture Archive (`433 / 708 / 2450 MHz`). Zenodo Record `4895133`, DOI: `10.5281/zenodo.4895133`.
2. ADALM-PLUTO `850 MHz` QPSK Hardware Link Archive (`QPSKlink.mat`). Mendeley Data, DOI: `10.17632/k72b4pnc5g.1`.
3. SDR OFDM Dataset v1 (manifest-verified, excluded from QPSK time-domain streams), commit `6f9821d6390d212884fea3d6621267ebe70c7246`.
4. Archived Repository Verification Artifacts: `research/stage9a/inputs.json`, `research/stage21_realrf_archive/results/stage21_o_results.json`, and `research/stage20_pairformer_cpu/results/stage20c_results.json`.
5. K. G. Wilson, "Confinement of quarks," *Physical Review D*, vol. 10, no. 8, pp. 2445–2459, 1974.
6. A. Singer, "Angular synchronization by eigenvectors and semidefinite programming," *Applied and Computational Harmonic Analysis*, vol. 30, no. 1, pp. 20–36, 2011.
7. F. P. Cantelli, "Sui confini della probabilità," in *Atti del Congresso Internazionale dei Matematici* (Bologna, 1928), vol. 6, pp. 47–59, Zanichelli, 1929.
8. M. Fréchet, "Sur les tableaux de corrélation dont les marges sont données," *Annales de l'Université de Lyon, Section A: Sciences Mathématiques et Astronomie*, vol. 14, pp. 53–77, 1951.
9. F. Wilcoxon, "Individual comparisons by ranking methods," *Biometrics Bulletin*, vol. 1, no. 6, pp. 80–83, 1945.
10. A. C. Cameron, J. B. Gelbach, and D. L. Miller, "Robust inference with multiway clustering," *Journal of Business & Economic Statistics*, vol. 29, no. 2, pp. 238–249, 2011.
