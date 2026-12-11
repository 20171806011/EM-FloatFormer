# Held transmission-line standards: magnitude, one phase anchor, or phase slope?

On three held physical line standards (nominal lengths 450, 900 and 3500 µm), all 451 transmission-magnitude bins recover their order, but a single calibrated 10 GHz phase sample estimates length more accurately: **9.38 vs 83.61 µm mean absolute error**. Swapping the anchor to 60 GHz while keeping the principal-branch readout reverses two of the three comparisons. Stripping both the filenames and their length-bearing headers is still insufficient to create a blind ranking test: acquisition time alone orders all three correctly.

This is a small same-session, held-length interpolation experiment and a finite robustness control for EM-FloatFormer Q2/Q10. It is **not** a new Q16 environment, a model training run, an independent electrical-delay standard, or a statistical conclusion about 10 GHz versus broadband.

## Source, target, and lock

[Ziad Hatab's original measurements and calibration example](https://github.com/ZiadHatab/multiline-trl-calibration/blob/fb73c1c563bec2c82749ad005df73cfd7c5ff29e/example_1.py#L65-L86);
[six original Touchstone standards](https://github.com/ZiadHatab/multiline-trl-calibration/tree/fb73c1c563bec2c82749ad005df73cfd7c5ff29e/s2p_example_1). Files identify WinCal, calibrated data from an MS4647B, collected during a single 35 minute interval on 2021-09-16 (35 minutes and 7 seconds). The source states that first-tier calibration was already applied. Its **second**-tier fit uses all six; we do **not** use it or its fitted propagation constant. Independence here is from the source's nominal geometry labels (not derived by our decoder from S21), not from a second measurement of the actual fabricated length, reference-plane distance, or electrical delay. We did not independently audit the upstream first-tier calibration.

The split, target and predictors in [LOCK.txt](LOCK.txt) were written after reading the author's metadata but before inspecting the trace values (not externally preregistered). Development standards: 200, 1800 and 5250 µm; hold 450, 900 and 3500 µm in their entirety. The 200 µm standard supplies the common complex or magnitude reference as appropriate. All scales are learned on development only. One held record is one physical standard in this archive, not 451 independent examples or an independent session.

**Inputs.** S21 is the second complex entry of the 2-port Touchstone file (RI). All spectra have 750 bins, 0.2–150 GHz; use the same 451 bins from 10 through 100 GHz for all broadband tests. Length reported below is nominal total length = predicted excess over the 200 µm reference + 200. The pairwise task is which held standard is longer, not the sign of an independently timed flight.

- **Magnitude:** at each bin fit a forward attenuation coefficient to the development log-magnitude ratios versus excess length through the origin by unweighted least squares. Invert the fitted vector for a new record by ordinary least-squares projection (no intercept, regularizer, tuned hyperparameter, or per-held-geometry adjustment). The unknown-gain variant first removes each trace's own across-band mean.
- **Broadband phase:** fit the slope of minus unwrapped phase of the complex ratio versus frequency with a free phase intercept. Invert the development fit of this slope against excess length (0.00763647 ps/µm). The held fitted delays themselves are 1.8211, 5.2999, 25.1179 ps relative to the reference. These are derived observations, not timing targets or an instrument-certified group-delay accuracy.
- **Single anchor:** learn the phase per unit length on the development standards at the chosen frequency, taking the development branch from its full sweep starting at 0.2 GHz. The held input consists of **one phase relative to the reference at that frequency**. Interpret it on the principal branch only, with no turn count or geometry side information. Broadband development calibration and same-session phase registration are part of the method; these are not uncalibrated one-point snapshots.
- **No signal:** report the mean development length. A separate contamination control reads only the length in the NAME header (filenames also disclose it). After inspecting headers we added a time-only test: learn the sign of the time–geometry slope on development and apply it to held pairwise order, not the time-to-length calibration.

## Results

| Held input | 450 µm prediction | 900 µm prediction | 3500 µm prediction | MAE (µm) | Correct strict order / 3 |
|---|---:|---:|---:|---:|---:|
| Magnitude | 363.40 | 820.77 | 3415.01 | 83.61 | 3 |
| Magnitude, scalar level removed | 263.67 | 734.71 | 3322.30 | 176.44 | 3 |
| Broadband phase slope | 438.48 | 894.02 | 3489.20 | 9.43 | 3 |
| One 10 GHz principal phase | 436.86 | 897.57 | 3487.42 | 9.38 | 3 |
| One 60 GHz principal phase | 438.26 | 895.76 | −892.04 | 1469.34 | 1 |
| No signal, development mean | 2416.67 | 2416.67 | 2416.67 | 1522.22 | 0 (3 ties) |
| Header NAME only (leak) | 450 | 900 | 3500 | 0 | 3 |
| Acquisition time only (leak), order only | — | — | — | — | 3 |

Why the implausible negative prediction? The 3500 µm standard has a 60 GHz principal phase difference of −3.1323 rad under our minus-phase convention. The learned period is 2190.56 µm; that decoder is two turns away for this standard. With a turn prior or second frequency, 60 GHz need not fail. Likewise there is no evidence that magnitude never carries phase/delay information: this lossy family **does** retain length order in its power spectrum. All pairs are comparisons of just three standards, not independent trials. The 0.05 µm difference between the phase-slope and 10 GHz MAEs is not a ranking that generalizes.

## How close are the measured magnitudes to a genuine ambiguity?

For each held pair, form their measured dB difference vector d. We ask for the smallest per-record, per-frequency symmetric perturbation radius which permits *exactly the same observed magnitude vector* under both standards, with independent hypothetical perturbations in the two worlds. With absolute level retained it is half the largest absolute entry of d. With an additional free scalar level on each record, first shift one record by minus the midrange of d; the residual threshold is one quarter of the range of d. The bin-by-bin midpoint witnesses sufficiency; the most separated bin (or pair of extrema with unknown level) witnesses necessity. These values are computed on floating-point traces, **not** instrument resolution, a measured noise envelope, or evidence that the unmodified spectra are equal.

| Pair (µm) | Absolute level: minimum ±dB | Independent scalar gain nuisance: minimum ±dB | Relative shift on first (dB) |
|---|---:|---:|---:|
| 450 / 900 | 0.105074 | 0.049892 | −0.110364 |
| 450 / 3500 | 0.557338 | 0.229562 | −0.655553 |
| 900 / 3500 | 0.459113 | 0.189757 | −0.538712 |

Example: under the first pair's declared overlap model, anyone seeing the common vector must report the same result in both worlds. A single deterministic length report therefore incurs at least 225 µm absolute error on one of 450 and 900 µm. Without the assumed nuisance, the original traces are distinguishable, as the pointwise ranking confirms. A common-mode gain shared by both worlds is not the free relative gain used here.

## Replay and verification boundary

    python3 replay.py --fetch --cache raw > replay.json
    cmp results.json replay.json
    python3 independent_check.py --cache raw
    lean Envelope.lean
    sha256sum -c SHA256SUMS

The default replay uses the Python standard library, checks commit-pinned SHA-256 for six original traces and the author's example, and does not publish original data. With an existing raw cache, omit `--fetch`. Float reports are rounded to nine decimal places; on other math libraries compare numerically to last-place tolerance if byte comparison differs. The additional NumPy script independently parses the files, swaps processing order, uses matrix least squares, and tests overlap at threshold and 1 microdB below. Checked five signal predictors within 1e−7 µm, all six threshold tests, and byte-identical repeated standard-library outputs.

[Envelope.lean](Envelope.lean) verifies three integer-tick statements in Lean 4.19.0: the componentwise common observation criterion, the free-offset extrema criterion, and the two-label scalar-report error bound. The kernel output and exact axioms are in [lean-check.txt](lean-check.txt); no sorry. The Lean file **does not** prove Touchstone provenance, floating-point arithmetic, measured delay, physical repeatability, or full pipeline accuracy.

A stronger follow-up needs blinded labels and order, repeat connections on multiple days with audited reference planes and a separately timed reference (e.g. independent calibrated time-domain metrology). Independent reconnects, not bins, should estimate the size and correlation of gain/shape perturbations before treating either threshold as a physical noise limit.
