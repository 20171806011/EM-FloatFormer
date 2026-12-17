# Predict whether an answer changes, not just how far the gain can move

In the previous WiAR replay a nearly covering gain interval certified zero
panels. Here, predicting the **probability** of crossing a grade boundary
beats a constant-by-lag baseline on a new held-out archive. It still does not
establish a useful rule for skipping measurements.

The calibration split consists of D and E, both already used for development;
the test split consists of F. The archives and eligible trials are locked
in [the protocol](PROTOCOL.md). At each of three frame-index lags, 630
past/future pairs from 50 F trials generated 18,270 overlapping six-bin
panels. There is one held-out archive, not 50 independently documented
acquisitions. The target is whether the old and updated sorted *grade
multisets* differ. A grade is computed by the same quantizer as the parent
experiment; this is neither waveform prediction nor a radio intervention.

## The two boundaries

For each old magnitude m > 0 in grade j, unchanged grades allow gain
g in [lower_j/m, upper_j/m). Zero old magnitudes are unchanged for every
finite gain. Intersect over the six bins to obtain [L,U).
A common gain moves all grades in the same direction, so a changing bin
cannot be canceled by another changing bin when sorting these labels.
Under the exact real-arithmetic model the change probability is
F(L-) + 1 - F(U-), where F is the gain CDF. A threshold atom at L stays
inside; an atom at U changes the answer. The predictor counts the empirical
tail masses. The third arm stratifies that empirical distribution by
pre-reveal quartiles of recent relative anchor variation, with all edges
learned on D/E.

The test adjudicator uses the original floating-point quantizer. The
analytic boundary form agreed with all rounded-F outcomes, but for
178/168/130 forecast-panel calculations at lags 1/4/16, respectively,
a direct float quotient changed the empirical count relative to running
that quantizer; these counts sum comparisons across the two distribution
arms. Primary predictions use binary search with the original quantizer
on the sorted calibration gains, not floating quotients for threshold
atoms.

## What transferred, and what did not

Brier score (mean squared probability error, lower is better):

| Lag (frames) | Constant by lag | Two boundaries | Two boundaries + prior anchor variation |
| ---: | ---: | ---: | ---: |
| 1 | 0.19515 | 0.17343 | **0.16756** |
| 4 | 0.18428 | 0.16585 | **0.15668** |
| 16 | 0.15050 | 0.13634 | **0.13219** |

For the history arm and a fixed threshold of 0.10, 25/54,810
panel/lag observations are called stable, with zero changes among those
25. At 0.25, 208 are called stable and 38 change. Those 38 changes include
10 improvements and 11 harms; the rest change one wrong answer for
another. When we rank and retain the most stable-looking quarter, the
actual change rates are still 50.3%, 52.0%, and 62.5% by lag. Ties
in that descriptive ranking are broken by fixed input order. Do not infer
a statistical risk guarantee from the overlapping observations.
A change forecast does not say whether the update is worth performing.
The next test needs independent recordings and help/harm prediction under
a fixed observation cost, not simply a smaller Brier score.

## Verification

`bash verify.sh` downloads only D/E/F source archives (checked against
SHA-256), runs the replay, checks the result JSON byte for byte, and
retains the Lean output by comparison. Or pass local D, E, F archive paths.
Requires Python 3, NumPy, libarchive, curl and Lean 4.19.0
(`LEAN=/path/to/lean bash verify.sh`); tested on Python 3.12.16 / NumPy 2.3.5.
No recordings are redistributed. Data: [WiAR](https://github.com/linteresa/WiAR).
Scoring context: [Gneiting and Raftery](https://doi.org/10.1198/016214506000001437).

Lean kernel (`--trust=0 -DwarningAsError=true`) checks the finite integer
two-tail counting identity for arbitrary sample lists, its boundary-tie
witness, and a witness that the nearest margin alone does not determine
the change count. See [axioms](lean-axioms.txt). The real-valued
per-bin interval derivation is written; the original quantizer, monotonic
search implementation and CSI replay are tested numerically, not Lean-verified.
