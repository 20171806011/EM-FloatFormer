# Exact export alphabet at the six-bin boundary

Written corollary to CALIBRATION.md §5 plus a separate exact CPU replay.
Keep the same two ordered calibration ADC readings (six bins each) and
physical two-read deployment. For the budget b=3/400 and risk in (2),
the optimum needs **exactly 18 export labels** (five binary bits),
even if the calibration encoder may randomize. This is not a lower bound
for an alternative calibration sensor or a different physical live interface.

Condition on the full unordered histogram under the uniform prior.
Order and all private calibration randomness are independent of the
unknown phase given this histogram; they can only randomize the choice
of envelope module. For each export c, its downstream law after seal
has a fixed directional torque and a fixed expected optional-observation
rate when S is fair. Randomized probe selection inside that module is
already covered by the same-price bound and concavity in the
proof of (2).

At the optimum's strictly positive supporting price, each positive
histogram type has a unique optimal read rate: s=1/25 for distance 0,
zero for distances 1 and 2. The priced Bayes upper bound is a sum of
nonnegative losses relative to these per-histogram optima. Thus every
c used by a positive histogram must give the optimal rate and the
optimal nonzero torque parallel to that histogram's posterior direction
(void choices only on zero-mass outcomes). If a c is used by two
different (direction,optimal rate) pairs, the fixed module cannot
satisfy both equalities. Distance 0 gives six center directions at
positive rate; distance 2 gives the same six directions at zero
rate; distance 1 gives six distinct half-step directions at zero
rate. All 18 positive pairs occur. This rules out every ≤17-label
scheme, including arbitrary stochastic compressions. A proxy in an
additional register is outside the counted interface.

The opposite-bin histograms have zero posterior norm. They require
zero additional reads but no new label. Reuse two opposite zero-rate
modules from the distance-2 set; choose one for ascending arrival
order and the opposite for descending order. Given each opposite-bin
histogram, the two orders have equal probability for **every** unknown
phase (product probabilities of iid samples). Thus the torque cancels
pointwise and neither adds a read. There is no extra seed or subsequent
access to the order. The 18-label compiled controller reaches the same
pointwise frontier as the full histogram rule.

Replay from this subfolder (Python 3.11+):

    sha256sum -c SHA256SUMS
    python3 -B export.py | diff -u export.json -

No additional Lean claims for the finite-label combinatorial step:
the main package separately verifies strict supporting prices,
mixture loss, and the algebra underlying the directional frontier.
