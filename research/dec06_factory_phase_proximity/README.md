# External-site proximity ordering in the ARENA2036 factory

This transfers the fixed similarity ladder from the [laboratory delay
stress replay](../dec06_revisit_phase_ramps/README.md) to real
[DICHASUS ARENA2036 adxx recordings](https://doi.org/10.18419/darus-4062).
The site, receiver geometry and position instrument all differ from the
lab. The previous laboratory scores are not numerically comparable with
the broader distance bands here.

## Result

The strict cohort reproduced the advantage of keeping spatial phase
while removing spectral phase drift. **Across files with different
wall conditions, the per-tone and delay-search scores each placed the
closer candidate first 15/15 times, versus 13/15 for amplitudes and
8/15 for array-coherent phase without delay correction.** This was 14
distinct anchor ranges and seven unordered file pairs, not 15 independent
experiments. In that cohort median distances were 0.437 m versus 4.435 m.

Raw CSI, closer-first counts (half credit for ties):

| Near band | Reference condition | Anchors / unordered file pairs | Array-coherent | Delay-search | Per-tone spatial | Amplitude |
|---|---|---:|---:|---:|---:|---:|
| ≤0.60 m | both no wall | 9 / 4 | 2/10 | 9/10 | 9/10 | 6/10 |
| ≤0.60 m | both reflector | 11 / 3 | 3/12 | 12/12 | 12/12 | 11/12 |
| ≤0.60 m | different wall conditions | 14 / 7 | 8/15 | 15/15 | 15/15 | 13/15 |
| ≤1.50 m | both no wall | 38 / 6 | 27/44 | 42/44 | 42/44 | 30/44 |
| ≤1.50 m | both reflector | 27 / 3 | 20/39 | 39/39 | 39/39 | 29/39 |
| ≤1.50 m | different wall conditions | 57 / 11 | 44/88 | 88/88 | 88/88 | 55/88 |

The broad different-wall cohort was 1.044 m versus 5.157 m at the median.
Both changed-wall rows had the same per-anchor macro score of
1.00; amplitude macro was 0.857 (strict) or 0.596 (broad). The broad and
strict samples are separate draws from overlapping frames and must not
be combined. Applying the publisher offsets did not change the strict
cohorts' aggregate counts; in the broad changed-wall cohort coherent
went from 44/88 to 46/88, while delay-search and per-tone stayed 88/88.
The broad no-wall delay-search count declined from 42 to 41. The complete
JSON gives both arms per file-pair direction, including negative cases.
This does not show the timing error actually present in the hardware or
identify the cause of the score gaps.

Of 112 slices, 111 produced eligible anchors. 333 position-eligible CSI
records were used; maximum reported position-interpolation age
among them was 0.0627 s (rounded up).

## Method

The [publisher's acquisition page](https://dichasus.github.io/datasets/data/dichasus-adxx/)
identifies seven day-2 trajectories at nominal 67 dB receiver gain:
ad10/11/12/13 without the wall and ad21/23/27 with a metal reflector.
Ad23 is one part of a longer trajectory; the other part is not used.
Four 16-antenna arrays receive the same transmission, with independently
measured tachymeter positions. We take the first complete records in
each of 16 fixed 2 MiB slices per file, verify TFRecord CRCs and use their
recorded array mapping. One middle timestamp anchor per slice. Require
reported age to the closest tachymeter measurement ≤0.08 s. No CSI is
used to choose eligible triplets, and no score sees positions or times.
The near/far candidates for any anchor both come from the same other file.

The frozen bands are near ≤0.60 m (strict) or ≤1.50 m (broad), versus
2.50–7.00 m, measured horizontally. Each candidate is sampled uniformly
from its eligible set by a fixed seed. A cohort is unscored unless there
are at least eight unique anchor ranges and two different unordered file
pairs. Equal-normalization four-score ladder: array coherent modulo
offset, array max over the 64-bin delay grid, per-tone spatial phase,
and amplitude-only. The publisher's offset variant applies its
per-file antenna CPO and STO corrections (same formula as the
[calibration tutorial](https://dichasus.github.io/tutorials/tutorial/calibration/)).
These are supplied offline estimates, not an online calibration proved
available at inference, and are not guaranteed to be exact.

## Reproduction and scope

```bash
./fetch.sh inputs
./verify.sh inputs
```

Python 3.12.16/NumPy 2.3.5. The manifest pins all byte ranges and the
seven calibration JSONs. Verification checks their hashes, decodes CRCs,
checks amplitude-score invariance to the unit-phase calibration, and
compares the generated JSON byte for byte. This is an empirical replay;
no new theorem or Lean claim.

Files and sections differ in trajectories, acquisition times,
orientations and propagation conditions. The comparison is not a
randomized reflector intervention, and the sampling design does not
remove these confounds. The close/far bands intentionally leave a generous gap; the perfect counts
are not precise localization or fine-grained discrimination. There is no trained lab-to-factory transfer model,
absolute positioning, causal reflector claim, holdout at another
factory, or energy inference. Closely spaced frames and repeated
anchors make the counts descriptive; use per-anchor macro accuracy
and per-file counts in the JSON rather than treating pooled triplets
as independent observations.
