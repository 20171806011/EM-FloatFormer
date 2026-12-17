# A measured spectral line is not a commanded transmitter
A six-capture replay of [NIST MDS2-2628](https://data.nist.gov/od/id/mds2-2628), SDR0 IMD3 archive, for EM-FloatFormer’s distinction between evidence and independently verifiable cause. No model was trained. The physical IP3 phenomenon is not new; the contribution here is a reproducible held-setting question with an unsuccessful first gate, a calibration reference and two different answers to “is there a tone?”

## Observations and commanded inputs
The NIST configuration records specify RX center 701.5 MHz, RX gain setting 15 and 5 MS/s. In the third-order series the two commanded CW frequencies are 1702.5 and 2702.499877922 MHz; neither is in the nominal RF passband represented by the sampled ±2.5 MHz interval. The candidate 2f0−f1 is 702.500122078 MHz RF or +1,000,122.078 Hz in baseband. We used the per-row metadata, not the numerical bins in the [paper’s different tabulated example](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=934065). The measurement setup has independent generator settings and an average power meter, not a separate spectral truth instrument at the SDR input.

**The initial gate missed.** On the highest commanded setting (−6 dBm per source), the strongest bin within ±1 kHz of the metadata-only prediction was just 1.956 dB above its local median, failing the declared 10 dB test. A subsequent whole-band inspection found the +1,001,529.694 Hz line outside that gate. In the separate low-power direct-tone capture the actual maximum near nominal +1 MHz is +1,001,701.355 Hz. Merely passing the original gate on that direct recording is *not* evidence the peak lies inside it: sidelobes/skirt can pass a prominence test.

**Locked before reading two further I/Q files.** Add the direct reference’s +1,701.355 Hz bin offset to the predicted product, then search ±750 Hz around +1,001,823.433 Hz. Tolerance was chosen after inspecting the high-setting development example; this is a staged holdout, not an externally registered or blindly discovered frequency. The only repeated nonextreme power in this sweep is −8 dBm per source (rows 11 and 12). Both pass in both halves. The same positive line is the largest single bin over the positive spectrum above 20 kHz in both. The two records share a setting, archive and bench; they are not independent sessions. No model reaches an unseen device here.

| Two-tone or reference | Positive peak above local median (dB) | Negative mirror (dB) | Positive, first / second half (dB) |
|---|---:|---:|---:|
| Exploratory high (−6 each) | 38.361 | 31.204 | 38.338 / 38.630 |
| Held row 11 (−8 each) | 31.331 | 26.270 | 31.383 / 31.501 |
| Held row 12 (−8 each) | 31.539 | 26.796 | 31.492 / 31.716 |
| Low (−21 each) | 2.782 | 2.225 | 3.817 / 4.175 |
| 50 Ω termination | 2.010 | 1.914 | 3.510 / 2.925 |

For the high and held records, positive peaks are +1,001,529.694 Hz, 293.739 Hz below the calibrated prediction (not an exact match). The gate is also substantially wider than the 122.078 Hz spacing between the nominal product and the separate direct-tone reference. A pass cannot discriminate those two generator configurations by a unique peak frequency alone. The mirror near −1,001,530 Hz is real in the output spectrum too, not an independent negative control. The same recorded file supports “yes, a narrow in-band line is present in I/Q” and “no, neither configured generator was instructed to transmit that in-band line.” Configuration and matched-power comparisons are consistent with intermodulation in the overall measurement chain. They do **not** establish which component generated a signal, that nothing at this frequency physically entered the receiver, time-stamped event truth, or a general false-alarm rate. A separately characterized spectrum of the receiver input under the same settings would address the attribution gap. We did not estimate IIP3, input dBm from I/Q, or hardware energy.

## Replay
Python standard library plus NumPy (tested 2.3.5). Matching member names include the archive’s spelling “fundemental.” The acquisition settings and six GNU Radio complex float32 little-endian recordings are original NIST data; the repository only includes derived figures, scripts and their hashes. We did not compute a whole-archive SHA-256. The fetcher checks CRC and decompressed member SHA-256; the range mode also pins archive length and S3 ETag (not a SHA-256). Internet transfer is about 80 MB, not the full 773 MB archive, and extracted files take about 240 MB.

```sh
python fetch.py --data inputs     # or add --zip "/path/to/imd3 sdr0.zip"
python analyze.py --data inputs --output first-replay.json
python calibrated.py --data inputs --output held-replay.json
cmp first-replay.json results.json && cmp held-replay.json calibrated.json
```

Each spectrum uses disjoint 262,144-sample symmetric Hann windows, averages linear FFT-bin power normalized by squared window sum, then converts to dB in arbitrary units; bin spacing ~19.0735 Hz. The median reference uses all bins 3–10 kHz to either side of the relevant center. The whole record gives 19 segments, halves nine each; incomplete final segments are discarded. The reported local-median contrast is not an input power in dBm, calibrated SNR, or a noise-bandwidth-integrated ratio. Absolute calibration, detection probability and familywise false-alarm levels are not inferred. See the two selection protocols and per-member results JSONs for details.
