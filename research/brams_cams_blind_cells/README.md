# Finding the optical time inside a BRAMS radio recording

**Q1 / Q12 / Q15: real data, selected windows, one receiver.** Given a five-minute
recording already chosen by the source, can a radio-only scan rank the five-second
cell containing a time from an independent optical instrument?

On the six second-night recordings, the target ranks were **4, 1, 12, 17, 2, 7**
out of 58. Their sum was **43** (lower is better), versus **144** using the first
night's typical position. Only **one** target was the top cell. A single wrong
exchange of two within-file offsets improves the sum from **43 to 20**. This is
evidence for a shortlist in this archive, not identification of a particular
echo, a blind survey of meteors or a measurement of arrival-time accuracy.

## What was actually joined?

- [J. Balis, BRAMS trajectories package v1.1, Zenodo 7686085](https://doi.org/10.5281/zenodo.7686085)
  (2023, CC BY 4.0), used with attribution to Balis, BRAMS and CAMS-BeNeLux.
  We independently process the WAVs and the authors' tabulation of optical
  observations, not raw camera images. No source data are redistributed.
- [Balis et al., Radio Science 58, 2023RS007697](https://doi.org/10.1029/2023RS007697)
  ([open paper](https://orbi.uliege.be/bitstream/2268/306194/1/Radio%20Science%20-%202023%20-%20Balis.pdf)).
  Section 3.2 and Table 1 explain the selection from 948 optical trajectories:
  detections by at least six stations including Humain, favouring underdense
  echoes. Section 3 also includes simulations. Section 5 compares real radio
  reconstructions with those ten optical cases. **Independent instrument does
  not mean independent case selection.**
- The pinned ZIP index has 730 entries, 349 WAVs in ten trajectory directories.
  Use every directory, exactly one BEHUMA SYS001 WAV per ID. Only those ten
  waveforms are scored. The CAMS Number joins the directory; the Observed date
  and Ref Time (UT) floored to five minutes must match the filename. All ten
  match, with unique PCM hashes, non-overlapping nominal blocks and no exclusions.
  The first observing night (July 29–30, 2020: 79, 105, 188, 282) supplies one
  position baseline. The **entire second night** (July 30–31) is held out.
  Adjacent recordings 532 and 536 illustrate why six cases are not six
  independent nights.
- The target is the within-block Ref Time **plus (Tend − Tbeg)/2** in seconds,
  precisely the convention of the archive's `GetMeteorTimingCAMS.m`. Tbeg is
  not invariably zero. Using Ref Time + (Tbeg + Tend)/2 instead moves individual
  times by up to 0.25 s but changes none of these ten cells. This checks the
  cell convention, **not** an absolute camera clock. A luminous interval, trail
  scattering at a receiver-specific point, receiver delay and a power peak
  need not coincide (paper §4–5). No propagation or receiver-delay correction
  is inferred here.
- Crucially, the source's `TimeExtraction.m` uses the supplied timing to locate
  an approximate sample before peak search. Its cached fits, trajectory
  outputs and station choices are **not** discovery features or ground truth
  for this test. The filenames alone already specify the five-minute block.

## Frozen full scan

[Protocol](protocol.md) was fixed after inspecting the archive layout, code,
headers and worksheet schema, before inspecting optical seconds or waveform
scores. [Rankings](predictions.json) were saved and hashed before revealing
the optical times. This is an analyst freeze on an existing public archive,
not an external preregistration, a blinded data custodian or a prospective test.

1. Check RIFF/PCM16, beacon, receiver, sample counts and BRA2 pulse pairs.
   Across the ten files all 2,988 PPS entries advance within files at 1 s and
   5,512 or 5,513 samples per step. Use BRA1's 5,512.5 Hz, not the integer WAV
   field, and interpolate centre times between PPS pairs, using zero-based
   sample coordinates. BRA1 starts are 0.145397–1.095510 s after filename
   stamps. All PPS spans cover [5,295) s; there is no edge extrapolation in
   the search. [Predictions](predictions.json) include per-record coverage.
2. On the full record, form 688-sample symmetric Hann frames every 344 samples.
   In each retained frame, sum power divided by the per-frequency median over
   retained frames. Bins 113–137 span approximately 905–1,098 Hz around the
   1 kHz audio beacon. Take the largest score in each of 58 disjoint five-second
   cells; higher is better, ties earlier. Whole-record normalization makes this
   **offline**, not causal. The scorer uses no optical time, directory ID,
   absolute date, cross-station fit or learned parameters.
3. Reveal CAMS times, using half-open cells. Rank 1 is best. Sum one rank per
   held recording, never per frame. [Report](report.json) contains both nights,
   every signed peak offset, baseline orders and the complete 6×6 cost matrix.

| ID | Nominal UT block | Optical target (s) | Strongest frame (s) | Target rank | Off-band rank |
|---:|:-----------------|-------------------:|--------------------:|------------:|--------------:|
| 477 | Jul 30 22:05 | 179.265 | 180.020 | 4 | 1 |
| 532 | Jul 30 23:00 | 202.905 | 203.370 | 1 | 6 |
| 536 | Jul 30 23:05 | 115.215 | 233.704 | 12 | 53 |
| 598 | Jul 30 23:40 | 234.970 | 69.423 | 17 | 7 |
| 709 | Jul 31 00:45 | 220.865 | 80.920 | 2 | 5 |
| 773 | Jul 31 01:25 | 38.380 | 72.276 | 7 | 42 |

| Rule | Rank sum | Top 1 | Top 3 |
|:-----|---------:|------:|------:|
| Beacon-band scan with PPS | 43 | 1/6 | 2/6 |
| Same band, clock zero at filename; no PPS | 54 | 2/6 | 3/6 |
| Off band, bins 233–257 (1,867–2,059 Hz) | 114 | 1/6 | 1/6 |
| Distance to file centre (150 s) | 156 | 0/6 | 0/6 |
| Distance to first-night median (164.4975 s) | 144 | 0/6 | 0/6 |
| Oracle: fixed order using **held** position histogram | 21 | 1/6 | 3/6 |

The six target cells are distinct; the oracle just puts them first in one
common ranking. It is not deployable, but warns against a blanket claim that
all placement shortcuts were eliminated. Nor does the rank sum imply more
top hits than a naive clock: in 477 a 0.755 s discrepancy crosses a cell edge.
The off band is a control, not known empty sky.

## What can the alignment certify?

In each recording, score the six **relative** target offsets, including the five
from other recordings. The reference assignment is defined by the archive.
Enumerating all 720 permutations gives a median rank sum of 123, nine strictly
better than 43, one equal (the reference). These are **descriptive counts,
not a calibrated p-value**: observational selection and exchangeability are
not controlled. The alternatives are wrong-offset controls, not plausible
absolute-date pairings or corrections to the authors' IDs.

The two-by-two submatrix for 536 and 598 is `[[12,1],[5,17]]`. The correct
diagonal costs 29, the swapped offsets cost 6. This is why a good aggregate
rank against typical shuffles does not establish unique matching.

**Post-reveal boundary diagnostic.** The protocol specified integer shifts
−2, −1, 0, +1, +2 s (sums 107, 107, 43, 26, 36). Extending this to a continuous
common shift on [−2,+2] s requires only the target-to-grid crossings:

| Added to all optical offsets, ms | Correct | Swap 536/598 |
|:---------------------------------|--------:|-------------:|
| [−2000, −865) | 107 | 81 |
| [−865, −215) | 75 | 49 |
| [−215, 30) | 43 | 20 |
| [30, 735) | 29 | 23 |
| [735, 1620) | 26 | 20 |
| [1620, 2000] | 36 | 30 |

Just +30 ms moves 598 into a new cell. The same incorrect swap still wins
throughout the sweep. This is a sensitivity range, not an estimate of clock
uncertainty; it does not cover arbitrary station- or event-specific shifts.

**Post-reveal alternative task.** Supply the six candidate offsets and rank
only among those six in each recording. Keeping the original grid gives
correct cost 12 with eight assignments better. Changing to five-second windows
**centred on each offered optical time** gives cost 8 and a unique minimizing
reference assignment. At −1 s one assignment beats it; at +1 s it ties.
Even the centred off band gives 11 with just three better and nine tied.
So a candidate-assisted match is a different task, sensitive to timing and
potential broadband cues. It cannot rescue the blind top-1 count or establish
which physical process caused the signal. All matrices: [audit.json](audit.json).

For true discovery, freeze a continuous observing period **before** optical
or radio selection, inventory missed as well as visible events, independently
calibrate time and geometry and adjudicate unmatched radio candidates. No
natural detection rate, false alarms per hour, model capability, station
transfer or subsecond onset claim follows from these selected positives.

## Reproduce on CPU

Python 3.12.16, NumPy 2.3.5 and (for the second workbook reader) openpyxl 3.1.5.
The [input lock](inputs.lock.json) pins URLs, member paths, range hashes,
uncompressed SHA-256, and Zenodo's published full ZIP MD5. The original run
used 12 verified HTTP 206 slices totalling **32,036,065 bytes** in the replay
set, not the full 1,021,872,542-byte ZIP. Each selected member is checked
against its directory CRC and pinned hash. The entire ZIP MD5 is checked
only with the optional `--zip /path/to/bramstrajectories-main.zip` instead of
`--fetch`. Keep the private working cache outside version control.

```bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
work=$(mktemp -d)
python archive.py "$work/cache" --fetch
python scan.py "$work/cache" "$work/predictions.json"
cmp predictions.json "$work/predictions.json"
python reveal.py "$work/cache" "$work/predictions.json" "$work/report.json"
cmp report.json "$work/report.json"
python audit.py "$work/cache" "$work/predictions.json" "$work/report.json" "$work/audit.json"
cmp audit.json "$work/audit.json"
```

With an existing cache, omit `--fetch`. The audit reads PCM again with
Python's wave module, uses a second optical spreadsheet reader, and checks
direct sine/cosine projections and a separate PPS interpolation against
the FFT: **all 1,740 cell ranks and 30 peak times** agree (time tolerance
0.1 microsecond for numerical replay, **not** absolute accuracy). This is
an empirical CPU check, not a Lean/kernel verification or a new physical law.
