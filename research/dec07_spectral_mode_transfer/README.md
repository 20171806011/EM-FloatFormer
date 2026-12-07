# A receiver can preserve changes across a block but suppress alternating changes

In a controlled splitter experiment, both Intel receivers retained the
interior amplitude contrast of a doubled frequency block, but transferred
almost none of the commanded alternating even/odd amplitude contrast in a
single signed scalar. The X310 saw nearly the full contrast in both cases.
This is a test of what the readout retains **about two specific patterns**,
not a claim that the full CSI makes the alternating command undecodable.

| Receiver | Doubled block interior / commanded contrast | Alternating interior / commanded contrast |
|---|---:|---:|
| X310 | 1.0004 | 0.9995 |
| Intel AX210 | 1.0089 | −0.0653 |
| Intel 5300 | 0.9911 | 0.0004 |

These are signed gain-free log-amplitude contrasts. For the block,
compare fixed inner tones to far tones; for alternation compare odd to
even tones away from DC/edges, dropping the odd pilots at ±21. For both
Intel devices the full-band centered regression is also small for
alternation: AX210 0.0469, 5300 0.0717, X310 1.0002. Thus the
reduction is not limited to the selected interior tones. The two
commands are not matched in amplitude or bandwidth, so this is not a
small-signal frequency-response characterization.

## A simple fixed local filter fails to transfer the AX210 response

Fit shared signed log-amplitude coefficients in frequency on February 3
block and alternating responses. Then freeze them and predict the
mean response at tones −18…−14 for the February 6 single-tone −16
command. All regressions use an intercept removed by per-schedule
centering. Compare target and prediction relative to the same far tones.

| Input to predictor | Taps | Training residual, log RMS | February 6 AX210 error, log RMS |
|---|---:|---:|---:|
| Digital command | 1 | 0.1898 | 0.1914 |
| Digital command | 3 | 0.0389 | 0.2175 |
| Digital command | 5 | 0.0385 | 0.2254 |
| X310 schedule profile | 1 | 0.1898 | 0.1805 |
| X310 schedule profile | 3 | 0.0387 | 0.2466 |
| X310 schedule profile | 5 | 0.0383 | 0.2592 |

In all four wider fits, the AX210 prediction at the lower adjacent
tone is positive, while the observed log response is −0.259. The X310
itself measures log response +0.915 at the commanded center versus
digital log(2)=0.693; using the measured X310 input does not fix the
AX210 miss. This rules out attributing the miss solely to a wrong
command-amplitude scale **in the specific tested fits**. It does not
exclude other fixed operators, nonlinear compression, per-tone
behavior, or capture-specific gain. For the 5300, widening from one
to three taps *does* improve held-out error in both input arms.

## Data, limits, and verification

- [Portner et al. §VI-C](https://arxiv.org/html/2605.26836v1#S6.SS3)
  already report AX210 smoothing of block edges. The
  [authors' pinned fixture](https://github.com/nzqo/sensession/blob/8f7e1fc68a62c606f36a3c48804e78e3a2fb0075/experiments/_10_averaging_investigation.py)
  sets even/odd factors 0.5/1.5 and doubles indices 24…39 in the
  DC-centered 64-bin OFDM ordering. This analysis reuses the same two
  [v4 archives](https://data.4tu.nl/datasets/48e1331b-91df-4e1a-906b-b0a0e9d16c74/4)
  as the [prior device transfer replay](https://github.com/20171806011/EM-FloatFormer/tree/093d5f2e60bded9f45edd790b362baf93adf14a8/research/dec06_cross_receiver_portner).
  It compares mode direction and tests signed, log-domain operators.
- Use the first antenna and stream and exact common signed tones.
  Check membership and timestamp gaps before joining the two Intel
  receivers. 982, 996 and 999 joined run frames for alternation,
  block and the isolated tone, respectively; 497 warm-up frames
  each. X310 fails the timing threshold and is summarized within
  each stimulus schedule, not used as a per-packet witness.
- Fits are unit-weighted across eligible tones within each schedule.
  Use the same center tones for all widths, excluding any whose
  ±2 neighborhood crosses missing DC. Train only on February 3;
  February 6 warm-up defines the measured response and the X310 arm
  also uses that day's observed source amplitudes. This is a
  previously inspected holdout and one held-out capture, not an
  independent replication, hardware test, or power measurement.
- No new theorem and no Lean claim. Both archive SHA-256 and publisher
  MD5 are checked. No raw capture is redistributed.

```sh
bash fetch.sh data
OPENBLAS_NUM_THREADS=1 python mode.py data > rerun.json
cmp results.json rerun.json
```

Two runs agreed byte-for-byte with Python 3.12, NumPy 2.3.5 and
PyArrow 21.0.0. The results include each tone forecast, fit rank,
and timestamp alignment summaries.
