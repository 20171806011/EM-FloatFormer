# Dedicated relational slots and Dot V2-B: two CPU falsification experiments

**DIAGNOSTIC_HISTORY_ONLY.** Base `ba9d18f5c433db8cb8c20415767152311fb99bb8`, `research/stage10-obs-to-operator-v2`. Simulated endpoint twins, previously inspected promotion split, one probe seed. These are external readout results, not RF measurements, native model answers, a new promotion round, or evidence of improved physical energy efficiency. No encoder training, no GPU calls/spend, no new selected arm, no Phase 3A admission.

## What the 116-token intervention establishes

**Keeping QR and the recon-only lane in different words works on both requested endpoints in this diagnostic.** The direct historical `24×192` amplitude shallow result was 510/512. In `24×2560`, *pure* `beta_s U h` and `U h` both score **509/512**, versus **0/512** for QR. Their flat linear readers score **462** and **472**. There is no large amplitude penalty intrinsic to learning the first `2560→64` projection in this setup. This favors H1 (interference in the previously tested shared-slot/reader route) over H2 as the main explanation. It is not a proof that every additive router must fail, that `U` is operationally lossless after BF16, or that the one-pair difference is significant.

BF16 calibrated shallow, **frequency / amplitude**: QR **407 / 0**; split48 recon **429 / 488** versus its matched constant **434 / 0**; full116 recon **473 / 478** versus its matched constant **370 / 0**. Both recon layouts exceed the QR frequency point and rescue amplitude. In split48 the recon frequency result is actually **5 pairs below** the constant: do not attribute its entire frequency gain over QR to recon. In full116 it is **103 pairs above** the constant. These are within-layout comparisons; full116 versus split48 also changes raw/meta evidence, coordinates and pooling. No noninferiority test or causal claim about attention from those cross-layout differences.

The table below lists **FP32 / BF16** both-correct *counts out of 512*, not marginal accuracy. A dash means not a predeclared fit. The pure-rel and split readouts use the same 16-channel spectral chart (duplicated for split); only full116 gets the static relational type bit. `beta_s = 0.6570129990577698`; no centering, RMS matching, QR admixture in the pure lane or learned gate. Each constant word uses the actual slot-specific legacy nuisance template, not zeros.

| Arm | Frequency shallow | Amplitude shallow | Frequency flat linear | Amplitude flat linear |
|---|---:|---:|---:|---:|
| `spec24_qr` | 409/407 | 0/0 | — | — |
| `rel24_uh_only_beta_s` | 0/0 | 509/509 | 3/3 | 462/462 |
| `rel24_uh_only_unit` | 0/0 | 509/509 | 3/3 | 473/472 |
| `split48_qr_plus_const` | 434/434 | 0/0 | — | — |
| `split48_qr_plus_recon` | 429/429 | 488/488 | — | — |
| `full116_qr_plus_const` | 371/370 | 0/0 | — | — |
| `full116_qr_plus_recon` | 473/473 | 478/478 | — | — |

The page is `[64 raw | 24 QR | 4 meta | 24 rel]`. The first 92 words, including all original metadata/QR words, travel by the frozen Stage 14B route. `is_rel` is zero on the original words, one on the appended ones (there the other three type bits are zero); the physical chart and public query overlaps are inherited from the corresponding scale/region. Timing/frequency interval channels are identically zero. The validity mask duplicates spectral validity. The full reader has **232,193** parameters for one output and **232,322** for two, below 250,000. Context accounting charges **116** per page, not 92.

Real-checkpoint tests compare whole `(116,2560)` BF16 twins, including signed-bit checks, not just summary norms: 16 C5 `power_only` pairs and 16 timing `metadata_only` pairs, zero relational-encoder calls for both cuts. Multi-page tests include masked, empty and partial pages; single-page tests compare every arm's 64-row FP32 streamed synthesis and BF16 export with direct packet construction. On the 1,000-page stress suite the FP32 prefix and BF16 inverse matched; candidate-vs-legacy max decoded difference **0.0**, **875/875** eligible pages below 0.02 NRMSE (worst **0.0028565962851041684**), **125/125** silence pages exactly zero. On each of the two 512-pair suites, raw and BF16-inverse DSP both scored **100%**: **0.0 pp** drop. This is zero *change* from Stage 14B, not zero BF16 quantization error.

## Dot V2-B: fixed representations on the real endpoint definitions

Dot's `H[24,192]` has 3 scales of trailing within-region FIRs and 8 hard time regions; it packs power, visibility, phase-reference products, directed later-times-earlier-conjugate products, and short ordered sample lags. It is directional in the region-edge index, **not an online/prefix-causal system**: Dot's reference uses a page-level peak threshold, and the scale-safe variant uses page-level visible RMS. Neither sees a hidden or padded sample. The carrier is not exported to the readout. No labels, interval masks, or endpoint names enter `H`. The labelled readers are fitted; the representation is not. `rms_norm` scales before any FIR/projection using only `A ∧ ¬T` and a `1e-12` floor.

Both variants pass Dot's original synthetic contracts, including the antipodal sign flip as distinct from reflection; the extra tests check gain, batch isolation and visible-only statistics. Independent comparison to the NumPy code in `V2-B.md`: **36 observations per variant** (128, 512, 8,192 samples; four gains; three visibility levels); worst absolute column discrepancy **8.882e-15 raw**, **1.666e-16 RMS** versus Dot applied to the corresponding input. Synthetic invariance is not endpoint accuracy.

| H | Reader | Amplitude | Frequency | Timing ID | Timing OOD | C5 OOD |
|---|---|---:|---:|---:|---:|---:|
| `v2b_raw` | `h_linear` | 252/252 | 0/0 | 0/0 | 0/0 | 0/0 |
| `v2b_raw` | `h_shallow_with_coords` | 217/217 | 166/166 | 5/5 | 0/0 | 0/0 |
| `v2b_raw` | `h_shallow_no_coords` | 39/39 | 249/249 | 0/0 | 0/0 | 0/0 |
| `v2b_rms_norm` | `h_linear` | 315/315 | 17/18 | 123/119 | 0/0 | 1/1 |
| `v2b_rms_norm` | `h_shallow_with_coords` | 486/486 | 512/512 | 362/362 | 2/2 | 0/0 |
| `v2b_rms_norm` | `h_shallow_no_coords` | 132/132 | 512/512 | 0/0 | 0/0 | 0/0 |

| H | Reader | Timing ID median (samples) | Timing OOD median (samples) | C5 wrapped median (rad) |
|---|---|---:|---:|---:|
| `v2b_raw` | `h_linear` | 1785.572998 | 2236.250488 | 1.570734 |
| `v2b_raw` | `h_shallow_with_coords` | 633.052612 | 1293.788818 | 1.570796 |
| `v2b_raw` | `h_shallow_no_coords` | 1888.334229 | 2047.710083 | 1.570793 |
| `v2b_rms_norm` | `h_linear` | 147.894012 | 1931.356689 | 1.582048 |
| `v2b_rms_norm` | `h_shallow_with_coords` | 66.327881 | 942.254517 | 1.570788 |
| `v2b_rms_norm` | `h_shallow_no_coords` | 1888.369629 | 2010.431641 | 1.570796 |

All timing medians are per-member **maximum absolute error over the two boundaries**. C5 medians are per-member absolute wrapped angular error; tables of errors use BF16-exported `H`. Timing ID is an independent train-regime suite (seed 2241500), evaluated with the *same* fitted weights as promotion/OOD, not a second fit. For a pair to count, both members must pass: exact amplitude sign, frequency sign and error ≤1/64 cycles/sample, both timing boundaries within 128 samples, or wrapped phase within π/4 radians.

| H | Precision | Twin L2 mean / median | Conjugate L2 mean / median | Distinct twins / conjugates |
|---|---|---:|---:|---:|
| `v2b_raw` | FP32 | 0.52832232 / 0.08064834 | 419.26274 / 3.561307 | 512 / 512 |
| `v2b_raw` | BF16 | 0.52832955 / 0.080620401 | 419.23498 / 3.5633163 | 512 / 512 |
| `v2b_rms_norm` | FP32 | 0.33385247 / 0.33360894 | 51.893568 / 53.484678 | 512 / 512 |
| `v2b_rms_norm` | BF16 | 0.33385754 / 0.33394727 | 51.893576 / 53.483248 | 512 / 512 |

**Readout verdict.** Visible normalization changes the coordinate shallow reader from **217 to 486** amplitude pairs and from **166 to 512** frequency pairs; without coordinates the normalized shallow frequency result is also **512/512**. It did not merely clean up infinities. Per variant, **101,449,728** feature scalars were checked across training, promotion, ID timing and C5 conjugates. FP32 and BF16 nonfinite counts, and FP32-nonzero to BF16-zero counts, were all **zero**. The largest observed BF16 magnitude was **20,864 raw** versus **14.1875 normalized** (FP32: **20,801.0234375** versus **14.156427383422852**). On the synthetic −60 to +20 dB sweep the normalized export is BF16-identical across tested gains.

**Timing:** normalized shallow + coords locates both twins on **362/512** ID, median **66.33 samples**, yet only **2/512 (0.39%)** OOD, median **942.25**. The prior recon-only shallow without coords got **305/512 ID**, **17/512 (3.32%) OOD**, median **85.6 / 440.5**. Dot does **not** beat that OOD baseline. The observed failure is transfer, not complete loss of time: the ID result needs coordinates in the tested normalized shallow instrument (0/512 without them). Dot supplies eight hard regions with eight subregion aggregates per scale. All three FIR scales share the same nonoverlapping grid, and the training/promotion generator changes duration, position, rise and carrier regime together. Cross-scale, offset-robust boundary localization is a plausible next test; none of those factors was isolated as *the* cause here.

**Phase:** all 512 antipodal twins and all 512 conjugates differ in both variants even after BF16. But all four shallow runs got **0/512**; only normalized linear got **1/512**, with median error **1.58205 rad** (passing requires ≤π/4). This is a literal nonzero count, **not a reliable C5 rescue**. The normalized BF16 twins' mean L2 changes in reference / directed-edge / local-lag / power-visibility columns were **0.333013 / 0.023177 / 0 / 0**; conjugation alone changed the local lags by **51.892475**. Thus responding to conjugation is not the same as reading the second burst's relative phase. The simulated second burst is `envelope × exp(i(2πνt+φ0)) × exp(iΔφ)`. Cross-time products can carry `Δφ + 2πνΔt` modulo 2π, and broadband region sketches also mix a distribution of lags. The training carrier is |ν|≤0.22; promotion has |ν| in [0.2201,0.36]. Explicitly carrier-aligned, within-observation long-lag products are a falsifiable alternative. Carrier wrapping is **an architectural hypothesis**, not a measured sole cause. Neither a nonzero feature distance nor an isolated correct pair proves a general phase readout.

**Decision for Colab Pro+:** retain dedicated recon slots as a viable *interface candidate* and normalized Dot as a strong no-SSL frequency/relative-amplitude baseline. Do not promote, buy compute or start broad SSL on this evidence. Before any later GPU proposal, pre-register a CPU demodulation/lag control and a multiscale boundary control; require generalization on independent seeds and untouched data with matched QR/nuisance controls. Those follow-ups were **not run**. This audit did not inject Dot into 116 tokens, train a language model, or demonstrate a four-endpoint packet.

## Execution and independent checks

- Disjoint Phase 2 train→promotion parameter signatures; 2,048 training **pairs** (4,096 observations) and 512 test pairs. Train order member 0 then member 1. FP32 AdamW, seed 2241900, 40 epochs × 32 steps, batch 128, lr 0.001, wd 0.01, clip 1, cosine to 0.00005; train-only coordinate calibration. Evaluation is FP32 or one RNE BF16 export followed by FP32 reader arithmetic, not BF16 training. Pair success, not accuracy averaged over the two members. All **18 + 24** frozen fits completed **1,280** updates each. The separate timing evaluation did not fit new weights. Representation/SSL updates: **zero**.
- Windows CPU-only Torch 2.12.1, four threads; both jobs used a kernel process-memory limit of **2,999,984,128 bytes**. The 116 audit kept compact FP32 coefficients and a temporary shared file mapping; the largest ambient mapping was **6,081,740,800 bytes** for 5,120 observations (including evaluation). FP32 DSP and `U h` are projected in the original order, then rounded once. This was never an ambient *private* training-set tensor. The mappings were closed on exit.

| CPU process | Driver wall (s) | Whole process wall (s) | Lifetime PeakPagefileUsage (bytes) | Peak working set (bytes) | Exit |
|---|---:|---:|---:|---:|---:|
| Dedicated 116 | 3121.700 | 3126.8121994 | 1,965,395,968 | 7,633,514,496 | 0 |
| Dot V2-B | 847.464 | 853.2806641 | 1,401,876,480 | 1,267,314,688 | 0 |

Peak working set can exceed the private cap because it includes file-backed pages. Whole-process times and peaks above were checked against the terminated child process handles (`GetProcessTimes`, `GetProcessMemoryInfo`) and included as `execution_audit` in each JSON. Both runs were local and sequential, **$0.00 GPU**.

- Standalone `test_phase2_v2_116tok.py`: **10 passed** (49.90 s); `test_phase2_v2b_encoder.py`: **20 passed** (4.77 s). Combined final regression: **30 passed** (33.83 s), 0 failed, 0 skipped. An initial test-only Windows math-library run aborted; the tiny synthetic masked-decoder check now uses FP64 einsum/Torch SVD least squares without a second threaded BLAS path. No outputs of that test decoder are used in either experiment.
- From the repo root, use `python -m research.stage14_open_signal.phase2_v2_116tok_cpu_ablation` and `python -m research.stage14_open_signal.phase2_v2b_baseline_cpu_audit` with `PYTHONPATH=.`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=4`, `MKL_NUM_THREADS=4` and the verified local checkpoint cache. Reproduce only in a fresh output location: drivers deliberately refuse to overwrite an earlier result. Full metric precision, all fits and per-slice distributions are in [116-token JSON](phase2_v2_116tok_cpu_ablation.json) and [Dot JSON](phase2_v2b_baseline_cpu_audit.json).
- Repository hygiene: six new Python files, two new JSONs, one report; `check_hygiene`: **9 scanned, 0 hits**. No edits to the old Phase 2 results, V2-A artifacts or immutable trees; no commit, push, Lean, Modal, Colab or accelerator execution.
