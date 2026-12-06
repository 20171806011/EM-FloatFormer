# One commanded change, different receivers: a date-held-out transfer test

On real bench recordings from
[Portner et al., dataset v4](https://doi.org/10.4121/48e1331b-91df-4e1a-906b-b0a0e9d16c74.v4),
a scalar learned on one date cuts cross-receiver prediction error on
another date. A more flexible five-tone **nonnegative** mixing model
adds nothing for Intel 5300 → AX210 and hurts the schedule-level X310
control. In the held-out recording the lower neighboring tone moves
in opposite directions on Intel 5300 and AX210, despite the transmitter
having commanded a change at just the center tone.

This isolates a receiver effect under a shared wired input, not a
wireless-environment generalization or a diagnosis of a particular
firmware component. The authors already report estimator smoothing;
we compare out-of-date prediction rules and distinguish agreement
with a receiver's measurement from agreement with the commanded change.
See [the authors' article](https://arxiv.org/html/2605.26836v1#S6) and
[pinned analysis/collection code](https://github.com/nzqo/sensession/tree/8f7e1fc68a62c606f36a3c48804e78e3a2fb0075).

## Capture and split

Use the paired magnitude schedules (block and alternating) from
`ax210_averaging.zip` on Feb 3 for fitting. Hold out the entire Feb 6
`methodology.zip` recording, including its receiver calibration data
on the prediction side. Test metadata commands a doubling of
magnitude at subcarrier -16, and no command change on the other tones.
This metadata is independent of the CSI readouts; it is not a proof
that the analog voltage incident at a card doubled exactly.
All runs use channel 11, 20 MHz, 56 common recorded tone indices, and
first antenna/stream by array position.

Both Intel receivers are paired by unique sequence number within
collection. The held-out run has 999 common packet indices, p99
same-index difference **4.3504 μs** vs median interpacket spacing
**2,000.014 μs**; its warm-up has 497 common indices. A fixed
p99 ≤ spacing/4 check passes all Intel pairs. This supplements the
shared capture configuration, not RF waveform authentication. X310
fails this same timing criterion for the test arm (p99 1,072 μs vs
1,915 μs nominal spacing), so its result below compares schedule
medians, not verified packet matches. QCA is excluded as its capture
uses separate interleaved frames.

Within each receiver, normalize each frame by four far tones; compute
run median shape divided by warm-up median shape minus one.
All predictions use measured source response, including source warm-up.
Training fits target responses on Feb 3 only, with either one scalar
or five nonnegative weights over local source fractional changes.
The target test warm-up and target reference tones are held by the
evaluator only to define receiver truth, never supplied to a prediction
rule. The normalization is a gauge choice for this diagnostic,
not a claim of operation under a new target hardware ADC scale.
Do not confuse one fitted scalar with measuring one pilot on the
test date; sparse *test-date* calibration is a separate open arm.

## Five-tone window around the commanded change

RMSE of the input-relative fractional changes on -18 through -14:

| Source | Rule | RMSE to recorded AX210 | RMSE to commanded change |
|---|---|---:|---:|
| Intel 5300 | Direct copy | 0.6965 | 0.5240 |
| Intel 5300 | One coefficient | 0.2525 | 0.2618 |
| Intel 5300 | Five local nonnegative weights | 0.2525 | 0.2618 |
| X310 (schedule-level) | Direct copy | 0.4823 | 0.2225 |
| X310 (schedule-level) | One coefficient | 0.1241 | 0.2069 |
| X310 (schedule-level) | Five local nonnegative weights | 0.3251 | 0.2840 |
| Recorded AX210, matched Intel arm | Evaluation target | 0 | 0.2722 |

For -17 / -16 / -15, the matched Intel 5300 readout showed
approximately **+76% / +150% / +74%**, and AX210 showed
**−23% / +45% / +14%**. The commanded change was **0% / +100% / 0%**.
Neither receiver's readings should be called analog ground truth.
The five-tone Intel fit puts all its weight at center and exactly
reduces to the scalar model. This only rules out improvement from the
specified fit in this holdout, not from local signed, complex, or
nonlinear calibration. The test consists of one perturbation schedule
on one held-out date, not 999 independent hardware transfer tests.
There is no energy measurement or language-model comparison.

## Reproduction

Pre-magnitude protocol SHA-256:
`d0ec1f7c6cdae5cf8b887338dd4a0d1ca241f8899becddd826425cbf1e0cc3f3`.
Use Python 3.12, NumPy 2.3.5, SciPy 1.17.0, and PyArrow 21.0.0.
The two public archives total 34.84 MB. The pinned archive MD5s
are also checked by the analysis itself. No raw records, timestamps,
or MAC addresses are republished.

```sh
bash fetch.sh /tmp/portner-archives
OPENBLAS_NUM_THREADS=1 python3 replay.py /tmp/portner-archives > /tmp/portner-replay.json
cmp results.json /tmp/portner-replay.json
```

This is observational analysis of the archive under an experimental
stimulus, not a new theorem; no new Lean statement is claimed.
