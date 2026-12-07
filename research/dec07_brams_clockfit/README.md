# BRAMS: Does a local-clock freshness gain survive clock regression?

A fixed-PCM diagnostic for M8. On the same 471 complete cases from 20 of
39 WAVs (290 windows from Humain), the apparent benefit of reading the
current calibrator instead of a 120-second-old calibrator is 0.532 Hz
under the previous local clock, but below 0.001 Hz under each common-rate
axis. Lower measured error is better; numbers are pooled window means.

| Frequency scale | Old, Hz | Fresh, Hz |
|---|---:|---:|
| Interpolated 5 s BRA2 rate, separately for each window | 1.185393 | 0.653309 |
| BRA1 header rate | 0.526620 | 0.526417 |
| Full-file affine fit for every receiver | 0.524106 | 0.523806 |
| PyBRAMS 0.1.1 default type and affine slope rule | 0.527271 | 0.527057 |
| One common affine slope fitted through query-window end | 0.523628 | 0.523282 |

Equal-weight WAV means for the final row are 1.538268 Hz old and 1.529102 Hz
fresh. Cases within a WAV are not independent. Other lags (5, 30, 60 s)
likewise show no material pooled advantage under the common-rate fits.

## Provenance and interpretation

- [Prior time-axis sensitivity replay](https://github.com/20171806011/EM-FloatFormer/tree/9e6f95f911f5d32b8d9b5ecc62fc131cc32a561b/research/dec07_brams_reference_age).
- [PyBRAMS 0.1.1 release](https://zenodo.org/records/15174740):
  archive SHA-256 7092d9d7c66584d6284c5974b58de2b045adea84ad264d702541ee718756ce97.
  In `src/pybrams/processing/signal.py`, the inferred default type is
  RSP2 when the sample rate equals 6048; in `processing/pps.py`, the
  RSP2 correction fits marker time on sample index by degree-one
  regression. The emulation uses its fitted slope, not its rounded
  corrected timestamps, since the PCM windows must remain fixed.
  It is not a run of the full PyBRAMS pipeline.
- Both Leuven files are classified RSP2 by that inference rule; this is
  not hardware inventory confirmation. Their 1,800 marker counts,
  0.1605 s median spacing and 7.1–7.2 ms affine residual RMS do not
  support treating each marker as an exact one-second GPS edge.
  [Balis §2.7](https://orbi.uliege.be/bitstream/2268/336409/1/PhD_manuscript_Balis.pdf#page=47)
  documents millisecond-scale uncorrected RSP2 timing artifacts.
  We do not identify the cause of individual residuals or prove which
  underlying timebase is right. In Leuven, local old/fresh 1.911/0.360 Hz
  becomes 0.01929/0.01933 Hz with the affine scale.
- The affine variants reuse the header-axis peaks and rescale both
  absolute peak frequencies before subtracting the 500 Hz separation.
  Their fits use markers only, not the scored beacon. The fixed-PCM
  diagnostic preserves earlier timestamp-interpolated window boundaries
  (potentially using a marker later than the boundary), and uses
  complete cases whose eligibility uses both tones. Thus the
  cutoff-constrained fit is not an end-to-end prospective validation.
  The target changes frequency scale with the predictions. There is
  no independent reference for true beacon frequency in this comparison,
  no universal lifetime estimate and no new hardware measurement.

## Reproduce

Fetch the same 39 archive WAVs with the pinned manifest and fetch script in
the [timing pilot](https://github.com/20171806011/EM-FloatFormer/tree/91925acd42a1de063383e5ae5256073826da9ac1/research/dec07_brams_timing).
Pass that directory (containing the pilot's `results.json` and downloaded
`data/`) to the command below. Each input SHA-256 is checked against the
pilot, and the local and header arms use the unmodified previous
extractor. The median spacing and residuals are reported for all files.

```sh
OPENBLAS_NUM_THREADS=1 python clockfit.py /path/to/dec07_brams_timing > replayed.json
cmp results.json replayed.json
```

Two runs were byte-identical with Python 3.12 and NumPy 2.3.5. No new
mathematical theorem is claimed; no Lean proof was required or run.
