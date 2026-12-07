# A calibration command for one late tone is not enough for five

**Exact input-span diagnostic, not a receiver measurement.** The
[pinned readout comparison](https://github.com/20171806011/EM-FloatFormer/tree/942de5ff2f67361dbfddafb1494e24c45d9bb8ea/research/dec07_spectral_mode_transfer)
used a block and an alternating command in development, then an
isolated tone. In an unrestricted linear map, those two commands
span just 2.3986% of the *squared* centered −16 query norm.
What is the best **one** extra command if we do not yet know which of
five nearby tones we will be asked about?

Keep the 56 signed tones with DC missing. Use the centered directions
of the old block (−8…7, excluding DC) and the old alternating pattern.
The late targets are centered isolated tones −18…−14. A candidate
command has equal absolute log amplitude at its nonzero coordinates,
is restricted to those five tones, and uses signs from −1, 0, +1.
Outside the five-tone neighborhood all uncentered coordinates are zero.
Overall sign does not change its span. This leaves 121 distinct
candidate directions, evaluated exactly.

| One additional command | Worst residual squared / original squared norm |
|---|---:|
| None | 97.60% |
| Observe −16 directly | 97.42% across all five; 0% at −16 |
| Best, at most 2 active tones | 97.41% |
| Best, at most 3 or 4 active tones | 97.31% |
| All five in phase | 80.29% |
| Best, all five available: (+, −, −, +, −) | **78.73%** |

The optimum worst squared fraction is 2884/3663. Even this command
leaves 88.73% of the worst-case query **norm** unconstrained.
The observation chosen to completely resolve one specific question
barely reduces the worst uncertainty over the five-question family.
This is a minimax choice, not the minimum-mean choice, and the table
counts commands, not RF energy or equal hardware cost. More active
tones may have higher aggregate modulation energy under equal
per-tone amplitude. Overall rescaling would not change the exact
noiseless span; it would affect measured signal-to-noise ratio.

## Meaning of the certificate

Use the Euclidean metric on centered commands. For calibration span
S and late query x let r=x−projection_S(x). If two linear operators
agree on S and their difference E has operator norm at most η, then
their predictions differ by at most η||r||, since Ex=Er. When r is
nonzero, the bound is attained by E=ηu(r/||r||)^T for a unit output
direction u. If the new command is v, its component w orthogonal to S
reduces the squared residual from ||r||² to ||r||²−(r·w)²/||w||².

The Python enumeration computes all projections over exact fractions
from the full 56 coordinates. An independent arithmetic certificate
uses the five-by-five Gram matrix of the query residuals multiplied
by 8596. For even/odd signs s_i = −1/+1, entry (i,j) is

```text
((56[i=j]−1)*614 − (225+15*(s_i+s_j)+615*s_i*s_j))/4.
```

This is obtained by inverting the two-column Gram with entries
615/56, 1 and 56 (determinant 614). Lean verifies the resulting
integer Gram entries and the lower certificate for each candidate,
and the upper certificate for the chosen vector, including positive
denominators. The Euclidean projection, operator-norm argument and
conversion from the full antenna experiment to these idealized
commands are written rather than formally checked.

A fixed shift-invariant three- or five-tap model imposes structure:
its lifted tone rows can constrain its coefficients even when
the raw full-command span is small. This result does not prove
those fits suffered from rank deficiency. It also does not claim
that a real receiver implements an arbitrary linear map, that the
discrete probe family is physically feasible at the desired power,
or that the computed optimum holds once measurement noise enters.
The exact ordered tone commands come from the
[authors' fixture](https://github.com/nzqo/sensession/blob/8f7e1fc68a62c606f36a3c48804e78e3a2fb0075/experiments/_10_averaging_investigation.py).
See [Portner et al. §VI-C](https://arxiv.org/html/2605.26836v1#S6.SS3)
for measured block smoothing; no new captures are used here.

## Reproduce

```sh
set -o pipefail
python design.py > rerun.json
cmp results.json rerun.json
lean --trust=0 -DwarningAsError=true Design.lean | tee rerun-axioms.txt
cmp axioms.txt rerun-axioms.txt
```

Two Python 3.12 replays were byte-identical. Lean 4.19.0 checked six
theorems. The exact candidate certificates are axiom-free; the
arithmetic lemmas use only the standard axioms shown in axioms.txt.
No `sorry` or `native_decide`.
