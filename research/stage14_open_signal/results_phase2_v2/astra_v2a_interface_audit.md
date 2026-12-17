# V2-A | DIAGNOSTIC_HISTORY_ONLY — retain the exact QR fallback

**Decision: do not select a nonzero gate or advance to Phase 3A.** The additive interface protects the inverse, not the locked shallow reader. None of the tested nonzero V2 arms passes even the historical frequency point guard. The best amplitude linear result is from **centered** recon; none of the V2 arms gets a single amplitude pair right with the shallow reader.

## What was bound to the checkpoints

- Audited the complete V2-A deliverable (including its synthetic-only validation) against local `ba9d18f5c433db8cb8c20415767152311fb99bb8`. Used the real Stage 14B full and s24101 QR, constant and recon-only exports. All four hashes match the historical screen (full digests in the [JSON](phase2_v2a_interface_cpu_ablation.json)). No weights were downloaded or pretrained.
- `q = β Q_s s` is the original FP32 Stage 14B spectrum. Add `U d` with no QR attenuation: derive **ambient** `U = orth_proj.orthogonal_u()`, not the local weight or `q_perp` alone. Cap the projected residual per slot, not the entire packet. A zero QR norm permits no injection. An acquired silent page need not have zero QR norm (the spectral features include headers/lifts).
- The encoder sees one `(B,P,L)` observation, **not** `B*P` independent observations. The center and cap are page-local; the output interleaves 64 raw, 24 spec and 4 meta rows **per page**. Use the legacy acquisition mask: all 24 spectral slots are valid on a positive-length page, even a partial one; do not infer the mask from a target interval or STFT band power. Honor page padding, effective sample counts and any observation holes on both branches. Single-page empty metadata and a padded multipage packet intentionally follow their respective legacy APIs.
- Independent legacy mode instances generate the original packet; `raw_only`, `meta_only`, `power_only` never call the summary. Eval zero gate/disabled returns QR, while the training zero gate is differentiable. Effective null writes preserve even signed zero at eval. FP32 math (including under ambient CPU autocast), one BF16 export. Raw/meta words are untouched. The only new trainable weights are **192 shared channel gates**; no clean text (`bypass=0.0`), task heads, labels, questions or recovered lane coordinates in the EBQ. The forensic probes do not ship.
- **Constant is ambiguous in v1.** Arm 3 and arm 5 hold the same actual 24-vector template fixed across *examples*. Its centered Frobenius norm is **97.67%** of its original norm. It is not constant across *slots*. Subtracting the first valid slot before the masked mean cancels a truly repeated vector word-for-word; the real-checkpoint test contrasts zero write with exactly 0.125 relative norm uncentered. For that different broadcast control the centered packet is identically QR, hence QR scores by identity, not a ninth fit.

## Fixed diagnostic protocol

Only `phase2_probe_train` → the previously inspected `phase2_promotion`: **2,048 / 512 pairs per endpoint**, disjoint parameter signatures, no new split. Member 0 then member 1; seed bases 2241000 / 2341000. Unmodified v1 fit/score routines, fit seed **2241900**, FP32 AdamW (lr 0.001, decay 0.01, clip 1, cosine to 0.00005), batch 128, 40 epochs = **1,280 steps per fit**. The shallow architecture is locked (232,129 parameters here); its weights are refitted per arm and its coordinate scale is calibrated on train only. Frequency interval coordinates are zero. V2 stress gates use `tanh(20) == 1` in FP32, **not a learned operating point**. No endpoint-specific tuning. There is no centered 0.25 arm in the requested eight.

The old spectral arms intentionally replay the v1 CPU operation order `a*(β Q_s s) + (ρ β)*(U h)` and original matrix shapes, not a reassociation of the products before rounding. All **nine available** complete historical records (fit metadata, FP32, BF16, LN metrics where applicable) match exactly; the old constant arm had only a frequency shallow record. This is not a comparison against the original 92-token P1 reader.

## Eight matched fits per instrument and endpoint

Both members correct out of 512 pairs; each cell is **FP32 / BF16**. The linear instrument flattens the same 24 × 2560 spectral slots; the shallow instrument also receives its locked coordinates. Neither receives raw or metadata tokens.

| ID | Arm | Freq shallow | Freq linear | Amp shallow | Amp linear | Max relative spectral inverse error¹ |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `qr_baseline` | 409 / 407 | 153 / 153 | 0 / 0 | 287 / 287 | 0.000641 |
| 2 | `a_qr_no_u` | 365 / 365 | 153 / 153 | 0 / 0 | 289 / 289 | 0.000629 |
| 3 | `old_mix_rho05_const` | 321 / 321 | 130 / 129 | 0 / 0 | 319 / 319 | 0.000736 |
| 4 | `old_mix_rho05_recon` | 315 / 315 | 122 / 122 | 1 / 1 | 478 / 478 | 0.000733 |
| 5 | `v2a_add_cap0125_centered_const` | 345 / 345 | 142 / 142 | 0 / 0 | 291 / 291 | 0.000642 |
| 6 | `v2a_add_cap0125_centered_recon` | 384 / 384 | 149 / 148 | 0 / 0 | 486 / 486 | 0.000630 |
| 7 | `v2a_add_cap0125_uncentered_recon` | 347 / 347 | 146 / 146 | 0 / 0 | 338 / 339 | 0.000637 |
| 8 | `v2a_add_cap025_uncentered_recon` | 267 / 266 | 130 / 130 | 0 / 0 | 439 / 439 | 0.000663 |

¹ Per slot, across the separate 1,000-page stress suite; the old attenuated arms are inverted with their known QR scale. This is not a success rate.

## Readout diagnostics (BF16 input, FP32 reader)

Frequency: the paired columns compare **refits** against QR. LCB90 is a descriptive one-sided 10th percentile (20,000 within-stratum paired bootstraps). “Frozen QR” instead applies the **very same** QR-fitted shallow weights and coordinate scale to each arm. RMS triplets are centered pre-LN / post-LN / post-pool **twin differences**, not a causal decomposition.

| ID | ΔQR pp (LCB90) | Fixed / broken pairs | Frozen QR /512 | Both signs % | Median / p90 abs. error | Twin RMS pre / post / pool |
|---:|---:|---:|---:|---:|---:|---|
| 1 | +0.00 (+0.00) | 0 / 0 | 407 | 100.00 | 0.00641 / 0.01611 | 0.029377 / 0.49523 / 0.95652 |
| 2 | -8.20 (-10.74) | 36 / 78 | 406 | 100.00 | 0.00606 / 0.02011 | 0.026662 / 0.49127 / 0.87139 |
| 3 | -16.80 (-19.53) | 29 / 115 | 160 | 99.80 | 0.00766 / 0.02355 | 0.026318 / 0.43947 / 0.82451 |
| 4 | -17.97 (-21.29) | 50 / 142 | 295 | 93.16 | 0.00667 / 0.09628 | 0.02364 / 0.36083 / 0.8247 |
| 5 | -12.11 (-15.04) | 41 / 103 | 372 | 96.88 | 0.00620 / 0.02829 | 0.031072 / 0.47187 / 0.98039 |
| 6 | -4.49 (-7.42) | 54 / 77 | 410 | 95.90 | 0.00522 / 0.02209 | 0.03184 / 0.53442 / 0.96837 |
| 7 | -11.72 (-14.65) | 43 / 103 | 385 | 99.61 | 0.00663 / 0.04247 | 0.028472 / 0.50831 / 0.93952 |
| 8 | -27.54 (-30.66) | 24 / 165 | 352 | 95.51 | 0.00919 / 0.04305 | 0.028815 / 0.37674 / 0.77013 |

Amplitude: straddling zero is necessary, not sufficient, for twin success. The injection ratio is relative to the **original** QR norm, averaged over both eval members and slots. At-cap is the fraction within 1e−5 relative of the ceiling; for uncapped arms it is undefined.

| ID | Straddle zero % | Frozen QR /512 | Mean abs. twin Δlogit | Twin RMS pre / post / pool | Mean injection ratio | At cap % |
|---:|---:|---:|---:|---|---:|---:|
| 1 | 0.00 | 0 | 2.0504e-06 | 0.0015755 / 0.0048791 / 0.00021613 | 0.00000 | — |
| 2 | 0.00 | 0 | 1.9579e-06 | 0.0014071 / 0.0049161 / 0.0002051 | 0.00000 | — |
| 3 | 0.00 | 0 | 1.9886e-06 | 0.0013671 / 0.0051645 / 0.00021038 | 0.50000 | — |
| 4 | 0.20 | 0 | 0.0013472 | 0.003369 / 0.020988 / 0.013611 | 0.50000 | — |
| 5 | 0.00 | 0 | 2.0471e-06 | 0.0015717 / 0.0049052 / 0.00021654 | 0.12500 | 100.00 |
| 6 | 0.00 | 0 | 2.0553e-06 | 0.0015948 / 0.0051399 / 0.00021563 | 0.04097 | 0.00 |
| 7 | 0.00 | 0 | 5.3407e-06 | 0.0016028 / 0.0049202 / 0.00030475 | 0.12500 | 100.00 |
| 8 | 0.00 | 0 | 1.9528e-05 | 0.001638 / 0.005286 / 0.00078714 | 0.25000 | 100.00 |

## Three diagnostic answers

**(a) Scaling versus injection.** Frequency shallow: **407 → 365 → 321**. Scaling alone costs **42/512 = 8.2031 pp**; adding the fixed legacy `U` template at that same scale costs another **44/512 = 8.5938 pp**. Together: **86/512 = 16.7969 pp** (48.8% / 51.2% of that observed drop). These are sequential controlled contrasts *including train-only calibration and refitting*, not a unique additive mechanism or a conversion of energy into accuracy. With the QR-trained weights held fixed the corresponding counts are **407 → 406 → 160**. Pure scaling scarcely harms that particular frozen mapping; the constant injection does. The old 75/25 energy split does not predict either contrast.

**(b) Frequency not protected at a nonzero gate.** Applying the historical nonblocking-endpoint point margin of −3 pp to this diagnostic reader requires at least **392/512**. At 0.125 the centered template, centered recon and uncentered recon reach **345, 384, 347**; at 0.25 uncentered recon reaches **266**. None passes. Centered recon improves markedly over the old recon mix (315), but is still **−4.49 pp**, with **54 QR errors fixed and 77 QR successes broken**. Its mean injected/original norm is only **0.01682**, max **0.06010**; the cap never binds on these frequency examples. Uncentered caps bind on every slot. With frozen QR weights centered recon instead yields **410**: the 384 score is not forced by lost spectral coefficients or even by unavoidable frozen-reader interference. Conversely the frozen reader itself falls to **385 / 352** at the two uncentered caps.

For `p=C(W e+b+α W_c c)`, `C=I−11ᵀ/64` and `σ²=||p||²/64+ε`, the local LN response to an injection is `diag(γ)(C−ppᵀ/(64σ²)) W U d / σ`. `Q_sᵀ U≈0` does **not** imply `CWQ_s` is orthogonal to `CWU`; biases, coordinates, learned projections and attention are not protected by the inverse. Both signs right is also insufficient: *both* absolute frequency errors must be ≤1/64. E.g. at 0.125 uncentered both signs are right on **99.61%**, but the p90 member error is **0.04247**. The fixed-weight and refit contrasts implicate reader access **and fit/calibration sensitivity**; nonzero LN/pool differences do not identify a single causal layer.

**(c) DC is removed; shallow amplitude is not rescued.** Before the cap, subtracting a valid-slot mean annihilates the page-constant component of `h`, **not** the Stage 14B page-RMS/QR signal. Of the aligned amplitude twins’ squared Δh energy, **106.31 / 116.27 = 91.43%** is in the page mean. This is geometry, not “91.43% of label information.” Slot-dependent clipping can also give a centered residual a new nonzero mean. At the matched 0.125 cap, centered vs uncentered recon yields **486 vs 339** amplitude linear (+28.71 pp for centering), yet **0 vs 0** shallow. Increasing the uncentered cap to 0.25 raises linear to **439**, still **0** shallow. These caps are ceilings, not matched realized residual norms. The AC component remains linearly useful despite deletion of DC; deleting DC is **not** an established cause of the shallow failure. No centered-0.25 comparison or V2-B effect was measured.

**Decision for V2-B.** Retain eval zero-gate QR as the safe default. Compare generic, task-blind DC/AC or separate QR/residual access with a train-only nuisance-template control and matched *realized* norms; the representation must make useful differences accessible through the same capped reader, not just through a known inverse or flattened linear fit. Do not ship an amplitude comparator, frequency head, label-aware gate, new token or clean-text path. Test routing alone, representation alone and the combination under a separately frozen plan, fresh data and independent seeds. No selection, phase/C5 repair or promotion follows from this history.

## Inverse and execution checks

- **P0 inversion, not P1 legibility:** on 1,000 original stress pages (seed 14001), all eight BF16 packets decoded to exactly the same raw waveform as QR. **875/875** eligible nonzero pages had NRMSE <2% (mean **0.23049%**, max **0.28566%**); **125/125** silent pages decoded to exact zero. On each actual 512-pair endpoint, raw DSP and BF16-inverted DSP both scored **512/512** (drop **0.00 pp**). This endpoint check ran the strongest nonzero recon adapter and an independent legacy inverse; it is not eight new independent DSP experiments or a complete P1/P0 requalification.
- **Spectral certificate:** let `k=βa`, `η=||QᵀQ−I||₂`, `ξ=||QᵀU||₂`, `r32=||e32−(k Q s+U d)||₂`. For the double-precision verification decoder the per-slot BF16 L2 error is bounded by `η||s|| + [ξ||d|| + sqrt(1+η)(r32 + 2⁻⁸||e32|| + sqrt(2560)·2⁻¹³⁴)]/k`. Here `η=5.47e−7`, `ξ=4.32e−7`. All **8 × 24,000** slot checks passed (max error/bound **0.16459**). Worst relative error across V2 arms was **0.000663**. The cap applies before BF16 export; subtracting the FP32 stored QR from the stored sum measures up to **0.25000009** at cap 0.25, not a guarantee about rounded BF16 words.
- **Resources:** Windows, PyTorch `2.12.1+cpu`, OMP/MKL four threads, original ambient FP32 AdamW; up to 1,258,291,200 bytes of transient file-backed rows per arm. A Windows job enforces a **2,999,984,128-byte** process commit limit. Successful process: exit **0**, **1,605.570 s** creation-to-exit (in-run timer **1,601.624 s**), **2,052,763,648 bytes** peak private commit (2.053 GB; 1.912 GiB), with matching internal and independent `GetProcessMemoryInfo` high-water readings. Not a working-set measurement. No remote jobs, GPU spend **$0.00**.
- **Recovery accounting:** before the successful run a process completed the same 32 fits, then exited **3** at P0 after **1,559.193 s** (peak **2,044,985,344 bytes**). A small reproducer isolated duplicate OpenMP initialization on the NumPy 1-D complex BLAS norm after Torch; no unsafe runtime override was used. Replaced that P0 norm by the resident Torch FP64 norm, checked P0 first, and added atomic incomplete journals. The final adapter also preserves signed zero on a null eval write and supplies consistent effective metadata; no change to the fitting kernel. **32/32 BF16 counts** matched the first log. Both process lifetimes sum to **3,164.762 s**; 64 fit executions, **32 distinct fits**, not two scientific replications. Only the successful run supplies the full metrics; independent lifetime records were added to its sanitized JSON.
- **Tests and hygiene:** `pytest research/stage14_open_signal/tests/test_phase2_v2_interface.py` → **18 passed in 34.57s** (0 failed/skipped). Includes 16 actual C5 pairs with full `(92,2560)` BF16 equality for every member pair and zero encoder calls under `power_only`; independent legacy raw/meta checks in all four modes, zero-gate train/eval and multi-page/hole/empty contracts. `research.stage10.common.contracts.check_hygiene` on the router, CPU driver, tests, JSON and this note: **5 files, 0 hits**. Old Phase 2 results and protected trees were not written; no commit/push or Lean run.

Reproduce from the repository root with `PYTHONPATH=.` and `PYTHONDONTWRITEBYTECODE=1`: `OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 python -m research.stage14_open_signal.phase2_v2a_cpu_ablation` (Windows CPU build, local verified cache). The result writer is `write_phase1_sanitized_json`.
