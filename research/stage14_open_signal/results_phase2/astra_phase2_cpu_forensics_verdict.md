# Phase 2B Option B verdict — stay in Phase 2 v2

**Do not promote an arm to Phase 3A.** Reconstruction-only learned a highly readable amplitude feature: the shallow reader gets **510/512** pairs right on its 192-dimensional summaries, but only **1/512** on their mixed spectral embeddings and **0/512** on the original full-token screen. That is an access problem, not absence of amplitude information. It is **not** the explanation for every endpoint: direct access to `h` does not rescue C5, and a timing readout that works on many same-regime pairs generalizes poorly. At fixed `rho=0.5`, even a constant lane hurts frequency. No single modification to the shallow head is substantiated as a cure for all four failures.

## Evidence and execution

- Original screen: P0 preservation passed **6/6** (raw DSP and BF16 inversion both **100%**; isometry error **6.68e−7**, maximum cross-U error **4.57e−7**). P1 passed **0/6**. A successful protected inverse is a different claim from legibility to a capped reader.
- New evidence: [`phase2_step12_cpu_forensics.json`](phase2_step12_cpu_forensics.json), schema `phase2_step12_cpu_forensics_v1`. Comparison: [original Step 12 screen](phase2_step12_screen_report.json), **not** a new GPU evaluation. All seven checkpoint SHA-256s matched that screen. Base `eff5d5f`; the pre-existing working tree contained the Phase 2 implementation, so the base commit alone is not a snapshot of this experiment.
- CPU-only PyTorch `2.12.1+cpu`, four threads, no remote jobs, GPU spend **$0.00**. Per endpoint: 2,048 training pairs in `phase2_probe_train`, 512 evaluation pairs in `phase2_promotion`, fit seed `2241900`, FP32 AdamW, batch 128, 40 epochs. **64 distinct probe fits × 1,280 optimizer steps**; Part (c) reuses Part (a), not an independent replication. The same-regime timing slice is diagnostic, not an additional model-selection split. No sealed template or second-seed result was used. Coordinate leak checks passed for timing and frequency.
- End-to-end process time **4,735.705 s**; JSON timer **4,727.522 s**. Windows `GetProcessMemoryInfo` peak private commit (`PeakPagefileUsage`): **2,401,865,728 bytes = 2.402 GB = 2.237 GiB**, strictly below even decimal 3 GB. Peak working set **3,050,328,064 bytes** includes mapped pages; this is not a claim of a sub-3-decimal-GB working set. Successful process exit **0**.
- Compact FP32 components are retained in RAM. For probe fitting/scoring the reference QR extraction batches and full-shape relational GEMM write to transient file-backed arrays, preserving FP32 reduction order before BF16 rounding. Up to 1,258,291,200 bytes of temporary spectral mappings cover one training view and both evaluation sides; they close after each fit group. AdamW still updates the original ambient-space weights. Geometry and backbone traces retain per-example scalars for global quantiles, not whole-dataset edge tensors. No end-to-end runtime speedup factor is claimed: the prior memory-exhausting run did not finish.
- Regression suite: **13 passed in 305.30 s**, no failures or skips. At 24 × 2560 the new tests check tensors, probe outputs and parameter gradients at absolute tolerance `1e-5`, relative tolerance zero, for QR/mixed and FP32/BF16 embeddings. An initial smaller-GEMM implementation crossed a BF16 rounding midpoint in testing and was rejected before scientific reporting. These are reference-path parity tests, not a claim that an unexecuted dense full-scale run was compared bit for bit.

## Diagnosis

**1. Amplitude — separate the trained feature from the reader.** On the full-token screen the linear gain from QR to recon-only is **+12.89 pp**, whereas recon-plus-op is **−3.91 pp** vs QR. In the new spectral-only test, recon-only raises flattened-linear BF16 accuracy from **56.05% to 93.36%** (+37.31 pp), but spectral shallow reaches just **0.20%**. The same recon-only `h` yields **83.79%** flattened linear and **99.61%** shallow with coordinates. Even step-0 `h` gives **97.27%** with that shallow family. The mix therefore contains a readable direction that the fitted shallow mixed-token reader almost never uses to put the twins on opposite sides of zero. In the original recon-only screen **100%** of twin logits had the same sign, although their mean absolute difference was **0.000368**. The new spectral reader's pre-/post-LN and pooled differences are nonzero (table below): it is not correct to say LayerNorm erased all differences. Projection, normalization, pooling and final decision calibration have **not** been independently ablated.

There is also an encoder/objective effect: direct recon-plus-op `h` scores **24.41% linear, 3.71% MLP, 0% shallow**; mean twin separation falls from **0.429** for recon-only to **0.154**. Conversely the untrained encoder has *larger* separation than recon-only and lower direct accuracy. Distance is not a substitute for label alignment. Patch-local amplitude scalars change more than the page-level scalar; their presence is a plausible source of signal, not proof the readout used a specific channel. The screen linear reader pools 19 vectors across raw, spectral, metadata and interval slots; the CPU spectral probes isolate a different view and do not decompose its +12.89 pp causally.

**2. Frequency — orthogonal dilution of reader access, not spectral destruction.** With `a = sqrt(1−rho²)`, the mixed vector per slot is `e = β(a Qs s + rho U h)`. Because `QsᵀU ≈ 0` and `QsᵀQs ≈ I`, `Qsᵀe/(βa) ≈ s` in FP32. Thus there is no requirement that a learned 64-wide projection or attention pool recover the original QR score, even though the spectral coefficients are recoverable by a known inverse. At `rho=0.5`, `a=0.866025`; the measured mean squared-energy shares are **75% QR / 25% injected**, with a **3:1** ratio for all five arms. The latter fraction is measured, not implied by orthogonality alone; it also depends on lane norms.

The constant lane has zero twin Δh yet reduces spectral-only shallow BF16 from **407/512 to 321/512** (−16.80 pp); recon-only gets **315/512**, recon-plus-op **316/512**. Constant injection keeps **99.80%** both signs right, but frequency requires the correct sign **and** absolute error ≤1/64 for each member. Direct recon-only `h` shallow gives **0.20%** at that tolerance. On the full-token screen recon-only fixed **4** QR errors but broke **68**, net **−12.50 pp** (paired delta LCB90 **−14.45 pp**). A bad SSL encoder is therefore **not necessary** for the drop. These controls support a common mixing/readout penalty; they do not apportion it uniquely among QR attenuation, the added direction, finite probe capacity, training dynamics and distribution shift. The **25%** power share is not a **25 pp** predicted accuracy loss.

**3. Timing — partial localization, poor transfer.** On recon-only `h`, shallow without coordinates gives **305/512 (59.57%)** same-regime but **17/512 (3.32%)** on promotion; median per-member maximum boundary error rises from **85.6 to 440.5 samples**. Each member must locate *both* boundaries within 128 samples. Timing interval coordinates are zero and the better of those two shallow readers used no coordinates at all. Step 12's 0% is not evidence of complete time invariance. Conversely neither same-regime accuracy nor a high marginal correlation establishes robust temporal localization. The promotion generator shifts several variables together; duration alone was not isolated.

**4. Continuous C5 — sensitivity survives, usable relative phase does not follow.** The second burst changes sign; its target phase shifts by π. For these twins the legacy spectral QR difference is exactly zero, so the mixed difference should have norm `β rho ‖Δh‖`. All five applicable arms pass; maximum absolute discrepancy **1.79e−7**. For recon-only, conjugation changes `h` by **0.229** on average and true twins by **0.0672**. Imaginary edges change strongly already at the stem, but the real state is identical through both local blocks; its mean relative difference is only **0.0534** after the last global block. The q0 readout pools values from that real state. Across all 12 direct-h readouts, **0/512** twin pairs meet the ±π/4 tolerance in either precision. Recon-only shallow BF16 has median wrapped error **1.571 rad** and marginal accuracy **23.54%**, not evidence of signed-angle recovery. Conjugation also reverses carrier sign; conjugation sensitivity alone is not chirality decoding. The evidence localizes a failure of **accessible, transferable phase representation under these readers**. It does not prove zero phase information in `h` or identify a single defective block.

## (a) Direct readouts

Values are FP32/BF16 **twin both-correct percentages**, not marginal accuracy. All probes fit FP32; BF16 rounds the embeddings before FP32 inference. QR here means the step-0 encoder when reading `h`, not a relational lane in the QR frontend.

| Endpoint | h source | Flatten linear | Flatten MLP | Shallow + coords | Shallow, no coords |
|---|---|---|---|---|---|
| amplitude_ordering | qr_rho0 | 70.51/70.51 | 90.04/90.04 | 97.27/97.27 | 97.66/97.46 |
| amplitude_ordering | global_recon_only | 83.79/83.79 | 93.55/93.55 | 99.61/99.61 | 99.02/99.22 |
| amplitude_ordering | global_recon_plus_op | 24.22/24.41 | 3.71/3.71 | 0.00/0.00 | 0.00/0.00 |
| open_signed_frequency | qr_rho0 | 0.78/0.78 | 0.59/0.59 | 2.34/2.34 | 0.98/0.98 |
| open_signed_frequency | global_recon_only | 0.00/0.00 | 0.00/0.00 | 0.20/0.20 | 0.20/0.39 |
| open_signed_frequency | global_recon_plus_op | 0.78/0.78 | 0.00/0.00 | 0.59/0.78 | 0.59/0.59 |
| onset_and_offset | qr_rho0 | 0.00/0.00 | 0.00/0.00 | 0.20/0.20 | 1.17/1.56 |
| onset_and_offset | global_recon_only | 0.00/0.00 | 0.00/0.00 | 2.34/2.34 | 3.32/3.32 |
| onset_and_offset | global_recon_plus_op | 0.00/0.00 | 0.00/0.00 | 0.00/0.00 | 0.00/0.00 |
| continuous_c5_phase | qr_rho0 | 0.00/0.00 | 0.00/0.00 | 0.00/0.00 | 0.00/0.00 |
| continuous_c5_phase | global_recon_only | 0.00/0.00 | 0.00/0.00 | 0.00/0.00 | 0.00/0.00 |
| continuous_c5_phase | global_recon_plus_op | 0.00/0.00 | 0.00/0.00 | 0.00/0.00 | 0.00/0.00 |

Same-regime timing slice (distinct train signatures, same seed policy as v1). Promotion has longer durations and different onset, rise, carrier and phase ranges.

| h source | Readout | Same-regime both (%) | Promotion both (%) | ID / promotion median max boundary error (samples) |
|---|---|---|---|---|
| qr_rho0 | h_linear | 0.78/0.78 | 0.00/0.00 | 555.7 / 1155.2 |
| qr_rho0 | h_mlp | 1.37/1.37 | 0.00/0.00 | 399.3 / 1059.9 |
| qr_rho0 | h_shallow_with_coords | 25.39/25.00 | 0.20/0.20 | 135.8 / 489.6 |
| qr_rho0 | h_shallow_no_coords | 31.25/31.05 | 1.17/1.56 | 125.6 / 375.8 |
| global_recon_only | h_linear | 0.98/1.17 | 0.00/0.00 | 465.8 / 1933.3 |
| global_recon_only | h_mlp | 2.54/2.54 | 0.00/0.00 | 440.4 / 1836.6 |
| global_recon_only | h_shallow_with_coords | 45.31/46.09 | 2.34/2.34 | 101.7 / 458.8 |
| global_recon_only | h_shallow_no_coords | 59.18/59.57 | 3.32/3.32 | 85.6 / 440.5 |
| global_recon_plus_op | h_linear | 0.59/0.59 | 0.00/0.00 | 707.6 / 819.2 |
| global_recon_plus_op | h_mlp | 0.78/0.78 | 0.00/0.00 | 561.2 / 1565.7 |
| global_recon_plus_op | h_shallow_with_coords | 5.47/6.05 | 0.00/0.00 | 209.0 / 613.8 |
| global_recon_plus_op | h_shallow_no_coords | 2.54/2.34 | 0.00/0.00 | 401.1 / 942.1 |

Spectral-only probes (24 slots, no raw or metadata embeddings). The v1 fitter supplies all-zero coordinates to `spec_interval_linear` (`use_coords=false`); its two interval slots therefore vanish. It is **not** a replication of the full-token Step 12 linear reader.

| Endpoint | Spectral source | Flatten linear | Shallow + coords | Scale/interval linear |
|---|---|---|---|---|
| amplitude_ordering | e_spec_qr | 56.05/56.05 | 0.00/0.00 | 5.08/5.08 |
| amplitude_ordering | e_spec_rel_global_recon_only | 93.36/93.36 | 0.20/0.20 | 28.71/28.71 |
| amplitude_ordering | e_spec_rel_global_recon_plus_op | 69.14/69.14 | 0.00/0.00 | 5.47/5.47 |
| open_signed_frequency | e_spec_qr | 29.88/29.88 | 79.88/79.49 | — |
| open_signed_frequency | e_spec_rel_global_recon_only | 23.83/23.83 | 61.52/61.52 | — |
| open_signed_frequency | e_spec_rel_global_recon_plus_op | 24.02/24.02 | 61.33/61.72 | — |
| open_signed_frequency | e_spec_rel_const_nuisance | — | 62.70/62.70 | — |

## (b) Geometry before readout

Mean twin L2 differences over 512 pairs. Zero in a nuisance row can be by construction: the deterministic random lane reseeds per batch, and both sides are extracted in the same batch order. The shuffled lane is not the h of the example it is paired with.

| Lane | amplitude_ordering | open_signed_frequency | onset_and_offset | continuous_c5_phase |
|---|---|---|---|---|
| qr_rho0 | 0.59751 | 1.6466 | 0.25517 | 0.20416 |
| const_nuisance | 0 | 0 | 0 | 0 |
| rand_nuisance | 0 | 0 | 0 | 0 |
| shuffled_mismatch | 0.59751 | 1.6466 | 0.25517 | 0.20416 |
| global_recon_only | 0.42894 | 0.89978 | 0.2849 | 0.067167 |
| global_recon_plus_op | 0.154 | 0.62611 | 0.16989 | 0.064619 |

| C5 lane | Twin ΔQR (max) | Twin Δh (mean) | Twin Δmixed (mean) | Mix abs err (max) | Conjugate Δh (mean) |
|---|---|---|---|---|---|
| qr_rho0 | 0 | 0.20416 | — | — | 0.6347 |
| const_nuisance | 0 | 0 | 0 | 0 | 0 |
| rand_nuisance | 0 | 0 | 0 | 0 | 0 |
| shuffled_mismatch | 0 | 0.20416 | 0.067069 | 1.79e-07 | 0.6347 |
| global_recon_only | 0 | 0.067167 | 0.022065 | 7.45e-08 | 0.22876 |
| global_recon_plus_op | 0 | 0.064619 | 0.021228 | 1.04e-07 | 0.68099 |

C5 twin backbone trace: relative differences use the mean of the two member norms per pair, then average over pairs. Edge sensitivity is not a signed-phase decoder.

| Encoder | Stage | Δz rel | ΔRe(edge) rel | ΔIm(edge) rel | Δreal state rel |
|---|---|---|---|---|---|
| qr_rho0 | stem | 1.425 | 1.319 | 1.504 | 0 |
| qr_rho0 | block_0_local | 1.43 | 1.295 | 1.524 | 0 |
| qr_rho0 | block_1_local | 1.427 | 1.274 | 1.541 | 0 |
| qr_rho0 | block_2_global | 1.427 | 1.263 | 1.538 | 0.07351 |
| qr_rho0 | block_3_global | 1.43 | 1.248 | 1.528 | 0.1034 |
| global_recon_only | stem | 1.429 | 1.319 | 1.504 | 0 |
| global_recon_only | block_0_local | 1.431 | 1.294 | 1.52 | 0 |
| global_recon_only | block_1_local | 1.417 | 1.277 | 1.53 | 0 |
| global_recon_only | block_2_global | 1.415 | 1.287 | 1.515 | 0.04119 |
| global_recon_only | block_3_global | 1.416 | 1.282 | 1.506 | 0.05339 |
| global_recon_plus_op | stem | 1.421 | 1.333 | 1.49 | 0 |
| global_recon_plus_op | block_0_local | 1.431 | 1.331 | 1.489 | 0 |
| global_recon_plus_op | block_1_local | 1.429 | 1.332 | 1.488 | 0 |
| global_recon_plus_op | block_2_global | 1.439 | 1.338 | 1.481 | 0.02522 |
| global_recon_plus_op | block_3_global | 1.441 | 1.343 | 1.477 | 0.02549 |

## (c) Two anomaly contrasts

Amplitude: original Step 12 **full-token** linear and shallow vs CPU spectral-only shallow and centering/pooling diagnostics. Dashes indicate a probe not requested by v1.

| Arm | Screen linear (%) | Screen shallow (%) | Spec shallow straddle (%) | pre-LN twin RMS | post-LN twin RMS | pooled twin RMS |
|---|---|---|---|---|---|---|
| qr_rho0 | 86.33 | 0.00 | 0.00 | 0.0015755 | 0.0048791 | 0.00021613 |
| const_nuisance | 87.30 | 0.00 | — | — | — | — |
| rand_nuisance | 80.66 | 0.00 | — | — | — | — |
| shuffled_mismatch | 83.98 | 0.00 | — | — | — | — |
| global_recon_only | 99.22 | 0.00 | 0.20 | 0.003369 | 0.020988 | 0.013611 |
| global_recon_plus_op | 82.42 | 0.00 | 0.00 | 0.0012722 | 0.0044244 | 0.00057691 |

| Endpoint | Δlog peak | Δrelative peak | Δlog patch RMS | Δlog page RMS |
|---|---|---|---|---|
| amplitude_ordering | 0.25614 | 0.38415 | 0.28065 | 0.0042292 |
| continuous_c5_phase | 0 | 0 | 0 | 0 |

Frequency: measured power fractions relative to the **mixed** spectrum. `a²=0.75` is the retention of **original** QR power, not its share of total power. SNR here denotes projected QR power / injected power, not physical channel SNR.

| Arm | Screen shallow (%) | Retained norm | Injected norm | QR power fraction | Orth power fraction | Power ratio |
|---|---|---|---|---|---|---|
| qr_rho0 | 93.95 | — | — | — | — | — |
| const_nuisance | 81.84 | 2.7875 | 1.6093 | 0.75 | 0.25 | 3 |
| rand_nuisance | 78.12 | 2.7875 | 1.6093 | 0.75 | 0.25 | 3 |
| shuffled_mismatch | 79.88 | 2.7875 | 1.6093 | 0.75 | 0.25 | 3 |
| global_recon_only | 81.45 | 2.7875 | 1.6093 | 0.75 | 0.25 | 3 |
| global_recon_plus_op | 82.23 | 2.7875 | 1.6093 | 0.75 | 0.25 | 3 |

## Next experiment: Phase 2 v2, with a stop rule before Phase 3A

1. **Start with the interface, not an endpoint head.** Keep the reversible raw/metadata path and the QR spectrum. In the existing token/width budget compare the fixed mix to a shared, question-blind observation encoder with separate QR and residual projections before normalization/pooling. Initialize the residual contribution to zero so the QR baseline is representable. Learn from signal-only SSL; do not insert a fixed amplitude comparator, frequency estimator, timing extractor or phase head. Separate normalization tests a concrete mechanism: the auxiliary unit-norm direction should not consume the base lane's scale by construction. Keep the original capped external reader as the promotion instrument; do not ship any forensic probe.
2. **Separate attenuation from injection.** In development only, pre-register QR alone, `a·QR` without injection, and norm-matched mixed QR with constant, shuffled and aligned `h`. Cross a small predeclared `rho` grid with the same initialization, exposures, fit schedule and compute budget. Diagnostic projection back onto `Qs` tests the predicted restoration of QR access; it is not a task-specific deployment shortcut. Require a gain beyond matched nuisance and a non-regression vs QR, not merely a larger Δh. Do not choose `rho` per endpoint.
3. **Then test the representation.** If routing restores frequency but not timing/C5, compare the existing real-state pool to a generic time-indexed latent reader with learnable long-range complex interactions (both real and imaginary components). Train it to reconstruct masked complex observations across random spans, lags, scales, carriers and windows, without endpoint labels, answer coordinates, or supplied burst boundaries. This tests whether relative phase survives the path into the summaries and whether local time evidence survives pooling. Ablate routing alone, representation alone and both, including untrained and shuffled controls; keep slot count, reader cap, evidence budget and training exposures matched. More auxiliary operator loss is **not** the default given the recon-plus-op amplitude result.
4. **Governance and decision.** Fix seeds, splits, budgets, endpoint definitions, thresholds, paired intervals, stopping and multiplicity treatment *before* v2. Treat this inspected promotion slice as diagnostic history, not fresh confirmatory evidence; develop on permitted train/proxy data only and reserve untouched splits and independent seeds for the locked comparison. EBQ is built from the observation **before and without the question**. No task-specific heads, no answer-derived metadata, no clean-text channel: **clean-text bypass = 0.0**. Verify P0, BF16 parity and leak/ablation checks again. Require the existing blocking-endpoint P1 and paired QR/control/nuisance gates and independent-seed confirmation. If no arm clears them, stop in Phase 2. The original decision remains `SINGLE_SEED_SCREEN_ONLY`, `selected_arm=null`; these CPU diagnostics grant **no** Phase 3A admission.
