# Correct the receiver frame, then test the propagation model

**Recorded result.** In two held office captures, using the documented reverse-branch phase correction restores close-to-unit phase-slope coherence on every paired sweep compared with either magnitude-matched bad-frame control. Yet after the repair, a single propagation term still leaves large structured prediction error; a fixed three-term predictor reduces it by 63% and 69% on withheld frequencies. At the independent 4-m setup, both corrected range estimators still miss the ±0.75 m criterion on **all 403 sweeps**. A well-aligned frame, a good fit to unseen CFR tones and a correct physical range are three different claims.

## Source, identity, and limits

The [public MCPD archive](https://doi.org/10.5281/zenodo.18153931) is due to Grega Morano, Aleš Simončič and Andrej Hrovat, CC BY 4.0. They describe the actual VESNA/AT86RF215 tone exchange, the initial PLL phase ambiguity, the required reflector conjugation, and a measured 1.8 m hardware distance correction. Their [two-way reconstruction study](https://doi.org/10.1109/ACCESS.2025.3649293) already documents multipath cross-terms and develops a reconstruction algorithm; this small audit is not a replacement for it. Its new comparison is deliberately equal-information frame controls crossed with a fixed channel model and an untouched-tone prediction score on entire held setup files.

The 7,311,651-byte ZIP is checked against the publisher MD5 and our SHA-256. Accept only its raw CFR (not raw ADC waveforms or the digitally interfered variants). Initiator I and reflector R are fields in the same archive measurement object. Pair by dataset digest, member digest, original measurement_index, and original tone ordinal across 160 documented centers (2401.0 to 2480.5 MHz). No waveform similarity or closest timestamp pairing. All 950 of 950 raw sweeps exactly reproduce their bundled TWCFR from I·conj(R). The publisher IDs cover complete setup-specific integer intervals, with no invalid/empty or repeated full directional-pair bytes. The release lacks per-exchange timestamps and radio serial numbers. This is the exact recorded exchange structure under the publisher's common setup and roles, not verified independent sessions, devices or synchronized RF ADC timestamps. Sweeps are not independent environment replicates.

Setup 1 (2 m, 106 sweeps) was permitted for file schema and sign convention. Setups 2 (3 m, 441 sweeps) and 3 (4 m, 403 sweeps) are held as entire setup groups relative to the fixed diagnostic. These are configurations of one known campaign, not unseen locations for the authors or new acquisitions. The physical separations are their declared geometry, not fitted from any signal arm. The 1.8 m delay correction is fixed from the publisher's archive text and main usage example, which removes it from all predictions. The ancillary plot places a 1.7 m schematic marker in one setup. The separate calibration run, uncertainty and hardware serials are not released in the archive, so neither number is treated as a fresh traceable timing measurement and we did not adjust the 1.8 m correction after viewing range error.

Previous project audits warn that same counts or a reprocessed axis need not be a new recording ([Q7 provenance replay](https://github.com/20171806011/EM-FloatFormer/tree/9e6f95f911f5d32b8d9b5ecc62fc131cc32a561b)), that fitting on one lineage can inflate apparent transfer ([POWDER held-session result](https://github.com/20171806011/EM-FloatFormer/commit/e6a9f8cc1e8861441a3b3278c4f150621c3cc1b4)), and that an uncalibrated complex shape has no absolute reference ([Q16 calibration closure](https://github.com/20171806011/EM-FloatFormer/commit/7796e0187468ce9897b9f07b9b7c9f52b4a8b8af)). This design locks row identity before transformations, forbids a filename/session identifier as a feature, and keeps the setup distance out of prediction. It does not reuse or score any prior DICHASUS held window.

## 1. Fix the known frame error without changing amplitudes or waveforms

On the same pair of raw CFRs:

- Correct: U=I·conj(R), undoing the publisher-documented hardware conjugation.
- Wrong frame: W=I·R, deliberate omission of hardware correction.
- No reverse phase: M=I·|R|, preserving reverse amplitude.
  
All three retain exactly the same ideal pointwise magnitude |I|·|R|; numerical relative amplitude disagreement is under 5×10⁻¹⁶ of sweep maximum. The paired comparison tests the necessity of that documented phase handling for this receiver calculation, outside the channel fitting model. It is not a new PLL intervention, does not estimate an absolute phase and does not imply that these devices or conditions generally have no unknown CFO.

| Entire hold group | Common valid sweeps | Median adjacent coherence, correct / wrong / reverse amplitude only | Correct beats each control | Median paired improvement vs wrong / no reverse phase |
|---|---:|---:|---:|---:|
| 3 m | 441/441 | 0.993 / 0.391 / 0.473 | 441/441 | +0.599 / +0.514 |
| 4 m | 403/403 | 0.993 / 0.533 / 0.391 | 403/403 | +0.457 / +0.600 |

Coherence here is absolute amplitude-weighted complex lag-one correlation across tones. It measures whether adjacent phase differences concentrate, not whether a phase, delay, distance, or a one-path model is correct. An almost perfect number alone cannot certify any of those answers.

## 2. Hold the repaired frame fixed and test the propagation model

Both fixed estimators fit only the 80 even-indexed tones of each sweep on the same allowed positive range grid. Neither can see the 80 odd-indexed values until scoring. One picks one delay/complex amplitude. Three-term OMP picks three delay/complex pairs with a 0.90 m minimum spacing, refitting them on those same even tones. This richer budget intentionally contains more fitted parameters, not more input or a separately calibrated receiver. The tested odd tones interleave within a single measured sweep, not an extrapolation beyond 80 MHz or a separate new physical measurement. Controls fit worse with three terms (see result), so capacity alone does not create the gains before the phase fix.

| Held setup | Median odd-tone normalized squared loss, 1 term → 3 terms | Paired improvement | Range MAE, 1 → 3 | Range hits within ±0.75 m |
|---|---:|---:|---:|---:|
| 3 m | 0.3675 → 0.1358 (−63.1%) | 441/441 | 0.662 → 0.662 m | 441/441 → 441/441 |
| 4 m | 0.3959 → 0.1221 (−69.2%) | 403/403 | 1.392 → 1.385 m | 0/403 → 0/403 |

The challenge "just correct the frame and use one delay term" therefore fails on measured, unconsumed spectral values. And "a better spectrum fit finds the LoS distance" still fails in the 4-m setting. Both range calibrations use one publisher-reported fixed bias. This test does not identify the true path count or separately quantify every lingering delay/gain/filter error. Two-way products can physically create middle-delay cross peaks, but assigning a specific observed peak to a specific reflection would require independent path evidence. No cross-link BER, mobility inference, learned model prediction, RF collection or new energy claim.

A practical consequence: track (1) independently checkable frame/link receipts with same-support controls, (2) model residual on unconsumed observations, and (3) external task truth separately. Do not authorize an answer or a weight patch from any one of these alone.

## Reproduce

The protocol and estimator code are hashed in the pre-score lock. The data preparation records source-document and member digests, separately materializes direction data and referee metadata, and never reads a holdout label inside the predictor. Predictions are hashed before the scorer joins the independent distance metadata. The raw data and per-sweep predictions are deliberately omitted; rebuild locally from the attributed public ZIP.

    sha256sum -c prescore.sha256
    python -B source_zip.py --download
    export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
    python -B audit.py prepare
    python -B audit.py predict
    sha256sum -c prediction-lock.sha256
    P=$(sha256sum private/predictions-only.json | cut -d ' ' -f1)
    python -B audit.py score --prediction-lock "$P" | cmp - result.json
    cmp private/source_manifest.json source-manifest.json
    lean PhasePower.lean | cmp - lean-axioms.txt

Verified on Python 3.12.16, NumPy 2.3.5, Lean 4.19.0. The Lean kernel checks four exact signed-integer algebra statements, including equal quadrature power for correct and wrong conjugation and factorization into direction powers (no sorryAx). It does not formalize complex floating-point processing, propagation or empirical acquisition.
