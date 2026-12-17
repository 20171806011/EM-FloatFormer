# Optimal average utility and the simultaneous-answer cap at one frozen bit

## Codebook characterization for two queries

A fully processed recording has history $H$. For late questions $s,r$,
let the true signed values be $Y_s,Y_r\in\{-1,1\}$. Score mean accuracy
for an equally likely requested question not yet known at sealing.
The hypothetical calibrated signed posterior means are
$$m_i(H)=E[Y_i\mid H],\qquad i\in\{s,r\}.$$
The encoder may compute on all of $H$. A one-bit terminal label
has precisely two possible outputs; a decoder seeing only this label
and the later question is equivalent to two two-coordinate codewords
$g,h\in\{-1,1\}^2$. Row-dependent hints, input-dependent public
state, raw rereads and extra observations are excluded. A fixed
schedule and any independent shared seed can be public; after
fixing the seed the codebook is fixed. Our experiment additionally
allows the encoder its recording-specific prelude calibration and
programmed receive mode while denying both as separately varying
decoder inputs. If the decoder sees such a mode, it may choose a
different codebook per mode and the one-global-codebook comparison
does not cover that budget. Independent shared randomness averages
deterministic codebook utilities and cannot improve their optimum.

The conditional reward of output $g$ is
$$
\tfrac12+\tfrac14(g_s m_s+g_r m_r).
$$
Thus the optimal write rule for a fixed $g,h$ chooses the larger
linear score, irrespective of whether the joint posterior factorizes.
Each task is assumed marginally balanced, so $E m_i=0$; the elementary
identity $\max(u,v)=(u+v+|u-v|)/2$ removes the common linear mean.
The codeword-pair differences, after taking absolute value and
dividing by two, enumerate precisely $0,|m_s|,|m_r|,|m_s+m_r|,|m_s-m_r|$.
Hence the best average accuracy over all one-bit schemes is
$$
  \frac12+\frac14\max\left\{E|m_s|,E|m_r|,
                       E|m_s+m_r|,E|m_s-m_r|\right\}.
$$
For unbalanced priors the linear term need not cancel, so this formula
is not extended by silently centering priors. "Joint" below is the
event both answers are correct, not the average of the two rewards.

## A strict benefit without storing which task was trusted

Write $A=|m_s|$, $B=|m_r|$. Assume the two posterior signs are
independent uniform signs **conditional on the pair of magnitudes**;
zero magnitudes can have unused independent dummy signs. This is a
symmetry of calibrated posterior evidence, not an assumption that the
two instruments or underlying targets are physically independent.
Then the mean of either absolute signed sum/difference over those
four equally likely signs equals
$$
  (|A+B|+|A-B|)/2 = \max(A,B).
$$
Both opposite-codeword diagonals are optimal. A particularly simple
one is $(+,+)$ versus $(-,-)$, write $\operatorname{sign}(m_s+m_r)$.
On unequal absolute scores its sign follows the more reliable task;
it does not store a task-ID bit. The improvement versus the better
global one-task specialist is exactly
$$
\tfrac14[E\max(A,B)-\max(EA,EB)]
  =\tfrac14\min\{E(A-B)_+, E(B-A)_+\}.
$$
Therefore it is **strict** exactly when each task has an absolute
posterior advantage on some positive-probability histories. This is
time/quality sharing in the sense of the loss being averaged across
the two possible late questions. It is not unconditionally better on
each of the two tasks and is not a claim about memory for two bits of
certainty. Sufficient for the same conclusion is a conditional
sign-exchange symmetry yielding the displayed magnitude average;
fixed correlation between signed posteriors can change the best
diagonal. The BRAMS condition neither verifies this symmetry
on calibrated posteriors nor fits the optimum codebook; it tests a
fixed matched-score policy motivated by the theorem.

Example: in two equally likely modes, two independent fair truth
signs are passed through independent binary symmetric observations
with reliability pair $(3/4,1/4)$ or the reverse, known at encoding.
This means posterior magnitudes are those reliabilities, with the
observed signs conditionally fair. Each specialist averages $5/8$;
one diagonal bit averages $11/16$; two separate signs average $3/4$
and are both correct with probability $35/64$. The one diagonal bit
is both correct with probability $7/16$ here. These exact calculations
use a synthetic fully calibrated law, not estimated probabilities
from the WAV fixture.

## Why simultaneous correctness is a stricter test

If the truth pair is uniform on all four possibilities (and is also
uniform conditional on any credit-free decoder exogenous state), any
one-bit decoder can output at most two distinct truth pairs. Even
an omniscient encoder cannot achieve both-correct probability above
$1/2$. A randomized decoder revealed via an independent seed cannot
beat the same bound by mixing codebooks. On every row, the number
of correct answers is at most one plus the indicator of both correct.
Thus its average-question score is at most $3/4$ for balanced truth
pairs, regardless of how well its per-task posteriors are calibrated.
These bounds concern one fixed set of answered pairs; giving the
decoder some hidden part of the history, letting it make a second
observation, or encoding again after the first question changes the
experiment.

## Kernel scope

[SharedBit.lean](SharedBit.lean) checks 19 declarations: score
identity, possible vector differences, centered finite codebook
reduction, paired-sign average and finite weighted optimum with
diagonal attainment, the magnitude advantage formula, the two-pair
support cap and per-record score inequality, and the explicit numeric
example. The use of conditional expectations, independence requirements
of the idealized example, and scientific eligibility of the detector
representation are written model assumptions rather than probability
library or hardware claims. [LEAN_CHECK.txt](LEAN_CHECK.txt)
records the actual compiled-module replay and standard axioms only.
The exact Python checker separately exhausts two-mode rational
codebooks and re-decodes the 3,840 answer positions in the recorded per-policy bitstrings.
