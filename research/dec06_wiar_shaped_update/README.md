# A frequency-shaped update from the same single anchor measurement

A correct reread of one frequency group can improve the other groups
even after comparing with a fitted predictor that reads nothing new.
The benefit depends on **which** observation is supplied. Substituting
a different trial's observation from the same activity removes the
improvement. Applying a learned frequency-dependent correction also
beats a learned common gain direction on these two archives, but that
more specific gain is small: roughly 0.1–1.2 percentage points for
whole-panel grades. Most of the improvement is available with the
simpler learned correction.

## Setup and results

Fit the no-read per-frequency forecasts only on B/D/E/F. These forecasts
use the present old magnitude and its difference from the previous-four
mean, at the target bin and at the anchor. Center and scale the four
features with training statistics. For the additional read, first
predict the anchor from its own past. One scalar innovation is the
actual future anchor minus that forecast. Fit how that innovation
projects onto each remaining frequency's forecast error. The matched
common-direction arm instead uses one shared slope along the old
magnitude vector. Both apply an additive correction to the same base
forecast; neither reads another new target. A/C are untouched before
this comparison, apart from archive/header screening.

| Held-out archive / lag | Raw scalar update | Learned no read | Learned common direction | Shaped, real anchor | Shaped, mismatched anchor |
| --- | ---: | ---: | ---: | ---: | ---: |
| A / 1 | 33.13% | 26.98% | 35.20% | **36.35%** | 24.68% |
| A / 4 | 33.43% | 25.96% | 38.04% | **38.64%** | 21.25% |
| A / 16 | 30.83% | 19.99% | 31.84% | **32.56%** | 16.76% |
| C / 1 | 26.27% | 21.82% | 29.15% | **29.25%** | 20.29% |
| C / 4 | 24.50% | 21.37% | 26.38% | **27.47%** | 17.09% |
| C / 16 | 22.84% | 18.72% | 23.23% | **23.66%** | 15.42% |

The table is whole-panel sorted grade-multiset accuracy. A frequency's
identity is not scored in that column. The grade thresholds are fixed
from each old reference after scaling by its non-anchor RMS. Each archive
has 29 overlapping panels per opportunity: 802 opportunities per lag
for A and 631 for C, not independent panel-level subjects. The real
anchor arm also lowers normalized amplitude MSE relative to the
learned no-read and learned common-direction arms in all six settings.
See [full results](results.json) for per-bin grade accuracy,
retain-without-read, normalized MSE and fitted coefficients.

The true-anchor increment over the learned no-read arm is 4.9–12.7
points on this test, much larger than the advantage of frequency shaping
over a learned common direction. This distinguishes using the newly
revealed reading from extracting more out of the same reading with a
more flexible correction. The mismatched arm substitutes an anchor
innovation from a different trial of the same activity, cycling trial IDs
and taking the same within-trial opportunity index modulo length.
This is a negative control, not a deployable arm or a formal
randomization test. There is no claim that the wider operator family
has achieved its oracle ceiling.

## Scope and reproducibility

Main limitation: the strict inherited decoder rejected 35 of 150
selected A trials and 59 of 150 C trials on format checks. Results
apply to decoded subsets only. Shared hardware, date and setup lineage
are not established. Lags are frame indices, not elapsed seconds.
No claim about a live intervention, causal source identification,
new-device generalization, energy, or language-model performance.
This is an empirical comparison using a conventional linear estimator;
no new mathematical theorem is asserted. The previous ceiling's Lean
scope is unchanged.

Run `bash verify.sh` (or pass A B C D E F archive paths), with Python
3, NumPy, libarchive and curl. The script enforces hashes and compares
exact output for the run. Tested on Python 3.12.16 / NumPy 2.3.5, with
one BLAS thread. See [locked protocol](PROTOCOL.md).
Source archives: [WiAR](https://github.com/linteresa/WiAR). No raw
captures are redistributed.
