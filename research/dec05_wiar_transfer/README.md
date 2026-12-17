# A gain interval can cover the update and still tell us nothing

**Result.** A cross-volunteer WiAR pilot reproduces local improvement with
simultaneous panel harm, but falsifies a practical idea: a single empirical
global error radius around persistence is not useful for certifying stable
six-bin answers in this replay. A wider interval can cover almost every
realized anchor gain and still certify no answers.

## Replay and separation

Calibration uses only volunteer D; evaluation uses only volunteer E. We
hashed the [D archive](https://github.com/linteresa/WiAR/blob/master/data/volunteerD_2.rar)
and [E archive](https://github.com/linteresa/WiAR/blob/master/data/volunteerE_2.rar),
read CSI members only, and matched five common activity IDs with 20 trials
each. The files have Intel 5300 30-group CSI, one transmit stream per
decoded frame. The test includes 1,165 past/future pairs at each index lag
and 29 overlapping six-bin panels per pair. The lag is a count of usable
frames, not a promised elapsed time. Volunteers are separate archive
labels; dates, device independence and within-volunteer acquisition
lineage were not established. Neither panels nor trials are independent
subjects. There is no resampling-based significance or population coverage
claim. See [protocol](PROTOCOL.md), fixed in the workspace before outcome
scoring but not independently preregistered.

For the ordered bins, targets are grades of the sealed future CSI
magnitudes under old-record thresholds. The grouped target is the multiset
of these six grades, not a ranking of frequency identities. A virtual
single-bin reread gives the magnitude ratio at bin 15 and updates the
old vector by multiplying by that ratio. A pre-reveal certificate checks
whether the lower and upper proposed gain produce identical grades at
every one of the six positions. It predicts whether an update can change
the answer, not whether that answer is right. This is replay, not
prospective data collection or an LLM experiment.

## What transferred

| Future lag (valid frames) | Individual bins helped / harmed | Whole panels helped / harmed | Same panel: more bins right, whole answer turns wrong |
| ---: | ---: | ---: | ---: |
| 1 | 4,083 / 3,632 | 5,556 / 5,151 | 293 |
| 4 | 5,181 / 3,471 | 6,153 / 4,545 | 325 |
| 16 | 7,163 / 3,459 | 8,075 / 3,433 | 238 |

Unlike the earlier Intel capture, **overall correctness increased on both
targets** at each tested lag. Yet on 856 panel/lag observations the same
update helps the individual bins while flipping a previously right whole
answer to wrong. This does not make 856 independent cases or reproduce the
earlier net decline.

## What failed

| Lag | D empirical 95th-percentile radius | E gain misses / 1,165 | E trials with any miss / 100 | E certified panels / 33,785 |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1.000 | 2 | 2 | 0 |
| 4 | 2.606 | 1 | 1 | 0 |
| 16 | 3.236 | 3 | 3 | 0 |

The D empirical median radius certifies just 26 of 33,785 lag-1 panels,
none at lags 4 and 16; it misses at least one gain in 46, 32, and 42 of
the 100 E trials, respectively. A zero radius certifies everything but is
wrong about invariance on 22,831 / 23,890 / 26,673 panels. These are false
claims of unchanged answers, not necessarily worse answers. None of the
empirical 80th-percentile radii certifies a panel. Full nonnegative coverage
certifies none. The next test should pit an estimate of *crossing the grade
boundary* against simply predicting a narrower gain interval, judging both
on locked, whole-recording splits. These observations rule out the tested
global-radius persistence policy as a useful certificate, not all
pre-reveal certificates.

## Reproduce

From this directory: `bash verify.sh` (Python 3, NumPy, curl, and libarchive;
tested with Python 3.12.16 and NumPy 2.3.5). Or pass two local archives in
D, E order. Input hashes are enforced; result JSON is byte-compared.
No source archives are redistributed. This is a new measurement on
existing public data, not a new mathematical theorem. The endpoint
identity is reused from the parent study and its Lean scope is unchanged.
