# Test a two-answer joint-update gate on held-out radio environments

A one-anchor follow-up improved whole-panel accuracy from 182/279 to
188/279 in this archival pilot. A signed joint gate achieved the same
188 while reversing fewer initially correct panels (4 rather than 7).
The marginal-only conservative gate achieved 183/279. This is
descriptive, not evidence that the signed gate has a positive
generalization advantage over always updating.

| Rule | Panels correct | Update proposals accepted | Help / harm |
|---|---:|---:|---:|
| Keep old | 182 | 0 | 0 / 0 |
| Always use new marginal modes | 188 | 32 | 13 / 7 |
| Accept if estimated joint score increases | 188 | 23 | 10 / 4 |
| Accept if estimated marginals certify an increase | 183 | 12 | 5 / 4 |
| Update only when both labels change | 181 | 10 | 3 / 4 |

The two-flip subgroup is an especially useful check. Its estimated
gain was +34/15 panels; the observed result was **−1** across just
10 such proposals. The identity that two flips with majority
marginals cannot harm *in expectation* assumes true conditional
probabilities, not the 15-neighbor frequencies used here. A ten-case
sample can disagree by chance or due to miscalibration; this run
does not distinguish those explanations. This distinction is why a
formal gate should not be advertised as a deployment guarantee
without measuring probability quality.

Replacing the follow-up with a deterministic half-fold circular
shift of the same receiver's follow-up features gives 140/279 for
always updating, 169/279 for the joint gate and 168/279 for the interval
gate. It is a deliberately misaligned data control, not a randomized
estimate of an effect. Keep-old remains 182/279.

## Fixed replay

Use the [MovementAAL UCI archive](https://doi.org/10.24432/C5761H),
as in the [earlier routing test](https://github.com/20171806011/EM-FloatFormer/tree/51560959d2e6a0259f83901870e0a1bcba0c364b/research/dec07_movement_receiver).
Train on two environments, freeze, and score the third; rotate
three times. Keep the 279 traces at least 24 samples long. The
two binary questions ask if mean normalized RSS at each of
anchors 3 and 4 is above that anchor's **training-environment**
median during samples 17–24. Neither target receiver's future
value is input. The prior representation uses all four anchors'
first 16 samples; the new observation is anchor 2 at samples 17–24.
Both before and after use five fixed statistics per permitted block.
Train-only coordinate scaling and Euclidean 15-nearest-neighbor class
counts estimate the four joint outcomes; marginalize these same
counts for per-question decisions. Gates run after one offered
follow-up; rejecting a change does not refund a read.

On one flip, given proposed confidence p and unchanged-answer
confidence q, valid joint gain spans
`[2 max(0,p+q−1)−q, 2 min(p,q)−q]`. On two flips the exact gain is
`p+q−1`. The interval gate accepts only if the lower bound is strictly
positive at the estimated marginals. The joint gate only compares
the old and proposed outcomes; it is not an unconstrained MAP search.

The three environments have been used in the project before. The
released RSS is already normalized over traces by the authors.
Device identity variation, measurements of the true
posteriors and energy are not available here. These are two threshold
questions on measured RSS, not answers about causal physics or room
classification. No fresh collection, no cross-device conclusion,
and no preregistered confirmatory claim.

## Run

Python 3.12, NumPy 2.3.5 and Lean 4.19.0. The archive is not redistributed.

```sh
curl -fL 'https://archive.ics.uci.edu/static/public/348/indoor+user+movement+prediction+from+rss+data.zip' -o movement.zip
OPENBLAS_NUM_THREADS=1 python gate.py movement.zip > rerun.json
cmp gate_results.json rerun.json
set -o pipefail
lean --trust=0 -DwarningAsError=true Gate.lean | tee rerun-axioms.txt
cmp axioms.txt rerun-axioms.txt
```

The loader checks SHA-256; two result runs agreed byte-for-byte.
Lean checks four theorems for the finite integer probability
numerators: the interval, attainment by completing the table,
two-flip exactness and nonnegative gain under true majority
marginals. The normalized probability interpretation and the
empirical estimation are not formalized. See the
[prior Q9 result](https://github.com/20171806011/EM-FloatFormer/tree/e844814dcf85042331a98c4a262f7b8c5bcd8283/research/dec07_panel_update_bound)
for the half-update-rate bound.
