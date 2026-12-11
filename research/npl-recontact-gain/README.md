# When removing a repeat-landing gain shift also removes a device label

A scalar offset removed most of the forward-transmission variation in one held group of real probe relandings. But applying that same invariance to attenuator recognition **reduced** transfer from 12/12 to 5/12 on four alternative measurement configurations. A nuisance observed on a thru is not automatically a nuisance for the task asked of a different device.

This is an EM-FloatFormer Q2/Q16 readout on an existing passive metrology experiment, not a new measurement campaign or a claim that mean removal always fails.

## Original measurements and what is held

Source: [Ausden, Ridler, Rumiantsev, Martens & Shang, dataset and readme, DOI 10.5281/zenodo.22658069 (CC BY 4.0)](https://zenodo.org/records/22658069); [authors' paper, sections II.D and III.A, DOI 10.1109/ARFTG65332.2025.11168146](https://zenodo.org/records/17425562). This derivative extracts forward S21 magnitude and adds held-group statistics and retrieval controls. No original traces or paper are redistributed here.

- The archive gives 20 main measurements (three named attenuators plus loads in five configurations) and **101 labelled thru repeat files**. Per the protocol, one probe was lifted, realigned and relanded while the *other remained in contact*. P1/P2 designate which probe was moved, not transmission direction. We always read S21. The P2 target group was withheld when building each P1 reference. W-band was designated before reading S2P rows. This is an observational split across **landing side**, not an independent day, wafer, laboratory or operator. P2 landings remain sequential, potentially correlated observations.
- The paper reports ten landings per side/configuration. Four configurations contain exactly 10+10; W-band has 11 distinct P1 files numbered 1–11 and 10 P2. The main analysis includes all released files; ID 11's reason is unknown. We check dropping it and each individual P1 file rather than interpreting it as a new independently confirmed physical recontact.
- The **same** three attenuator DUTs are measured on the same substrate, at the same manual probe station by the same operator. Only broadband attenuator templates are available to the cross-configuration decoder; all 12 banded DUT files are held. The four banded configurations share a VNA base; probe pitches/types, extenders and source powers differ from the broadband system. These are not four independent laboratories or twelve different devices.
- All records are author-calibrated multiline TRL with reference planes shifted to probe tips. The paper states the reference impedance is the characteristic impedance of the line standards, not renormalized to 50 Ω. The exported Touchstone header reads R 50; it is **not** evidence that the authors physically renormalized. We leave their data untouched. Different repeater thru IDs across setups are recorded in results.json; we do not compare their absolute levels as if identically mounted. No shape adjustment is trained on target devices.
- [LOCK.txt](LOCK.txt) records the split and full-band metrics chosen after reading the archive inventory/protocol and before inspecting any numeric trace. It is a local analysis lock, not external preregistration.

## What varied between physical recontacts?

For each configuration, average its P1 thru traces in dB at each native frequency. Subtract that fixed P1 profile from each P2 thru trace. The difference's frequency mean is the level offset; the **shape RMS** is its RMS after subtracting that one number. Summarize across held *landings*, not bins. The table reports medians unless stated otherwise. “Between” is the smallest distance over the three pairs of nominal 3, 6, 10 dB **attenuator** DUTs measured on the same configuration (one trace per DUT).

| Configuration | P1 / P2 traces | Band (GHz) | Median absolute level shift (dB) | Median shape RMS (dB) | Largest held shape RMS (dB) | Smallest between shape RMS (dB) |
|---|---:|---:|---:|---:|---:|---:|
| Broadband single-sweep | 10 / 10 | 2.5–220 | 0.004225 | 0.005651 | 0.007477 | 0.155165 |
| Coaxial | 10 / 10 | 2.5–50 | 0.004822 | 0.001001 | 0.001285 | 0.006046 |
| **W-band** | **11 / 10** | **75–110** | **0.053697** | **0.005093** | **0.009648** | **0.036581** |
| D-band | 10 / 10 | 110–170 | 0.002376 | 0.002626 | 0.003600 | 0.049619 |
| G-band | 10 / 10 | 140–220 | 0.002452 | 0.002183 | 0.004396 | 0.164492 |

On W-band the median full RMS is 0.054295 dB, against 0.005093 dB after centering. Within P2 alone, using leave-one-relanding-out profiles, the median absolute level shift is 0.044193 dB and median residual shape RMS is 0.003474 dB. Excluding unexplained P1 ID 11 gives held medians 0.053130 and 0.005152 dB. Other setups need not be level-dominated (see broadband and D-band).

On all five setups, the largest full-RMS deviation of a held P2 **thru** from the P1 thru mean is smaller than the smallest full-RMS separation between two attenuators; the same is true after centering. On W-band these full-RMS values are 0.103171 and 2.986199 dB, respectively. **This comparison does not measure any attenuator's relanding variability**, does not mean that the actual W-band DUT errors were caused by the thru-level offsets, and cannot set a universal tolerance.

## Does keeping shape alone still identify a DUT on another system?

For each held attenuator trace, choose the nearest of the three broadband profiles (same physical device IDs). Test full dB RMS and residual shape RMS under an independent scalar shift per trace. The planned broadband-to-banded resampling needs **no interpolation in practice**: all 191/141/241/321 test frequencies exactly match broadband bins. No frequency selection, fitted domain correction or test-label-based threshold is used.

| Held configuration | Full magnitude: predictions for 3, 6, 10 dB | Centered magnitude: same order | Correct, full → centered |
|---|---|---|---|
| Coaxial | 3, 6, 10 | 3, 3, 3 | 3 → 1 |
| W-band | 3, 6, 10 | 6, 6, 6 | 3 → 1 |
| D-band | 3, 6, 10 | 3, 3, 10 | 3 → 2 |
| G-band | 3, 6, 10 | 6, 10, 10 | 3 → 1 |
| **Total** | | | **12/12 → 5/12** |

These labels are *nominal attenuation classes*, so broadband level being informative is expected. The useful check is that even within-setup centered DUT separations larger than observed centered thru variation **did not guarantee** cross-setup centered-template retrieval. That test concerns this template rule, not impossibility for every shape decoder or cross-device class generalization. Retain both scalar level and residual shape, plus reference provenance, if later questions could need either. The next discriminating experiment would collect relandings of each attenuator itself across devices and operators, rather than substituting thru repeatability for them.

## Reproduce

    python3 replay.py --fetch --zip data.zip > replay.json
    cmp results.json replay.json
    python3 check.py --zip data.zip
    sha256sum -c SHA256SUMS

Python 3 with NumPy for replay; standard library only for the independent implementation. With a cached original archive omit --fetch. Zenodo MD5 3580300746156d05dbc5de8957f0b911; checked original ZIP SHA-256 cc60416c8c9f69e49783a8c6d669ccbc6bbeacde9644163f0f6b743a48d7d4cf. The independent script parses complex numbers separately, verifies 270 summary statistics and 72 candidate distances + all 24 predicted label sets, and reports leave-any-one-P1 sensitivities. Original measured data are not proof terms; no new mathematical theorem or Lean coverage is claimed for this empirical replay.
