# Near-posterior cost | one quarter-cell boundary | 13 Dec 2026

Fix only q=4 of passive P4. Error e is in absolute probability of next A;
x is the normalized filtered coordinate, starting at 1/2. Only actual
finite histories count, including the empty word. A causal deterministic
forecaster has at most four labels per time, may use time in its update and
readout, and must obey accuracy e for every history. At a common time
compare the reports on any two words with |x−x'|≤δ. Minimize the
supremum of the absolute report gap. The upper bound may happen to work
across lengths as well; this is not imposed in the lower bound.

Primary prediction at e=1/32: the optimum for 0<δ<1/4 is 1/16. At
the CLOSED endpoint δ=1/4 it jumps to 1/8, and stays 1/8 for
1/4<δ<1/2. The same comparison with strict |x−x'|<1/4 should instead
give 1/16. Do not replace actual dyadics by a continuum.

Sharper prediction at the SAME boundary, if direct from the prior
exposure proof: for 1/32≤e<1/24 the two respective costs are
(1/4−2e)/3 and 3/16−2e. In posterior units r=4e, the second bound
comes from simultaneous exposures (1/4, rank 0), (1/2, rank 2),
together with (0, rank 0) and (3/4, rank 2). The new upper rule has
fixed posterior-unit reports r, 1/4+r, 3/4−r, 1−r. Check both sides
and open versus closed endpoint directly. Do not analyze another jump
or another model. No fresh observations or fixed-decoder assumption in
the lower bound, no action, clock restriction, rounding or uncounted
state. Check rationals with Lean trust zero, a small exact finite
diagnostic of true words, and separate written steps. No edits to
earlier releases, remote actions or other research jobs.
