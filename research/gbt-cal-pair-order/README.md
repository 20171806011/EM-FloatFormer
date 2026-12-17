# Which spectrum contains the calibration source? A file-order control from Green Bank

In one Green Bank Telescope observation, picking the second member of each paired spectrum identifies the noise-calibration ON state perfectly. In a different observing project the same rule gets **every pair wrong**. On both, picking the spectrum with the higher median power across the central half of its channels identifies the state recorded by the acquisition system. Neither result localizes the physical diode switch in time.

## Test and results

We picked three files from the [observatory's dysh test-data tree at a fixed commit](https://github.com/GreenBankObservatory/dysh/tree/5e1d3cdf2530fa32a76177fb76b28c27e95f48be/testdata). The paths, split, direction of the spectral comparison, positional comparator and failure/coverage handling were written down before looking at FITS rows (local design lock: `LOCK.txt`; not an externally time-stamped preregistration). Each file is an observational excerpt used by the software project, not a random sample from the GBT archive. The earlier 2006 record is held out, not a prospective recording.

| Split, date; project | Restored rows | Eligible on/off pairs (unique integration times) | Higher median is ON | Positional ON rule frozen on dev |
|---|---:|---:|---:|---:|
| Dev, 2021-02-10; TGBT21A_501_11 (VEGAS, Rcvr1_2) | 80 | 40 (4) | 40/40 | 40/40 (later row) |
| Held, 2006-10-14; AGBT06C_035_01 (ACS, Rcvr18_26) | 160 | 80 (10) | 80/80 | 0/80 |
| Held, 2018-04-12; AGBT17B_456_03 (VEGAS, RcvrArray75_115) | 61 | 0 (0) | not scoreable | not scoreable |

The 2018 file contains **only CAL=F**. It is not a failure by the spectral rule, not negative evidence on the setup as a whole, and not another successful transfer. In the 2006 file ON always comes first; in the 2021 file it always comes second. Conditioning an order-only decoder on the held project/format and learning its convention could succeed; only the *frozen* positional comparator was tested. Giving each matched pair in both presentation orders makes either fixed-position guess right on exactly half the presentations, whereas the spectrum comparison is invariant. These two orientations count the same measured pair twice, not new observations.

**Pairing and blindness.** A candidate group must share DATE-OBS, scan, IF, polarization, feed, SIG, subreflector state, sampler and front end; no grouping key uses CAL or the power samples. Require two rows, one CAL=T and one CAL=F, identical source/frequency-grid/channel count and units, and at least one finite sample in the central half of each row. The evaluator uses CAL to identify eligible labelled pairs and score guesses; within each eligible pair the spectral classifier sees only the two uncalibrated count arrays. It uses the median of the finite cells of each array in zero-based channels [N/4,3N/4); ties abstain. There were no ties or median missing values in the eligible pairs. Pair boundaries are supplied, not predicted. These are multi-channel real spectra, not continuous baseband waveform samples; no single-spectrum classifier or run-blind pairing algorithm was evaluated.

**Which truth was measured?** The [observatory's SDFITS documentation](https://gbtdocs.readthedocs.io/en/latest/references/software/gbtidl/users_guide/access_data_files.html) describes storing calibration/signal phases individually. The CAL field records an instrument switching state rather than an annotation calculated by our spectral rule. The [VEGAS backend format](https://www.gb.nrao.edu/GBT/MC/dataproc/gbtVEGASFits/gbtVEGASFits/node8.html) distinguishes integrations, switching states and state-specific measured spectra; the [switch-state definition](https://www.gb.nrao.edu/GBT/MC/dataproc/gbtVEGASFits/gbtVEGASFits/node7.html) describes the control indication. We did **not** retrieve an electrical diode-current probe, an independent measurement of emitted power, or within-integration switch-edge timestamps. Do not treat a control indication as direct optical/RF truth or assume the two backends have the same switching period.

As a check that does *not* select on DATE-OBS, collect adjacent rows sharing the other eight scan/path keys and carrying opposite CAL flags. All 40 such adjacencies in development and all 80 in the first held file have **identical** DATE-OBS for the two rows, not successive timestamps. With the two storage orders opposite, numbering the records as two successive, physically timed waveform samples is unjustified. On the dates examined, 120 pairs represent only 14 eligible global integration timestamps across two observations at the same facility. The result is a real-spectra attribution/control check, not a detection rate for unseen installations, a timed-event benchmark, a blind per-hour false-alert estimate, or an EM-FloatFormer evaluation.

## Reproduce

Python 3 standard library; no model, GPU or external services after fetching the three public files (19,987,200 bytes total). From this directory:

```sh
python3 replay.py --fetch --cache radio_cache > /tmp/gbt-replay.json
cmp results.json /tmp/gbt-replay.json
```

Run again without `--fetch` to use an existing cache. The strict FITS parser handles only the layouts of these files, validates the primary/extension shape, one table, row sizes, data scaling and big-endian field types. Each file's pinned upstream Git blob ID is checked before decoding and its full SHA-256 is reported in `results.json`. This is a numerical replay of real measurements, not a formal mathematical theorem. The useful next experiment would need a genuinely independent timed diode-current or emitted-power witness, with held configurations; rearranging these same spectra cannot supply it.
