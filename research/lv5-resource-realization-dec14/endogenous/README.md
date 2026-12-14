# What has to survive when the measurements are controllable?

The fixed-calendar inventory theorem is **not** valid unchanged when
retained bits steer which measurements will become available. This
follow-on keeps independent immutable payload receipts, late joint
Bayes tests, and a common full-history reference. It changes which
physical locations can be reread, and accounts for navigation replies,
the lock state, and routing memory.

**Exact theorem.** If the old pilot identifies a hidden physical mode
and a controlled sensor either unlocks the payload bank or yields no
payload, a controller with K retained labels can cover the union of
K feasible navigation strategies. The optimal joint risk region is
the ordinary K-label inventory region scaled by the best **uncovered
prior mass**. The same labels double as route selectors and payload
memory; these are not two free registers. No raw-packet controller
or separate per-query routing choice was assumed in the converse.

**Genuine feedback.** For ordered modes, h paid comparisons followed
by one final unlock command can cover K·2ʰ modes with feedback and
only K·(h+1) if the thresholds are fixed before the replies. Both
bounds are achieved, for arbitrary mode weights up to exhaustion of
the modes. The noisy likelihood family and late tasks are unchanged.

**Imperfect pilots.** With a symmetric noisy pilot and h direct
sector attempts, for joint Shannon log loss the exact program
balances the number of label menus covering each pilot, then
allocates payload words via weighted convex bin sizes. Binary
2-bit payload / 1-bit memory example: optimum **0.489787 bits**
versus **0.625** for raw packet or route-only storage. A final
pilot reread in this result is explicit and paid.

**Missing invariant.** For each d there are two mode laws with the
same results on any proper subset of d gate probes but different
exact attainable risk floors. Conditional routing coverage under
one shared label budget cannot be replaced by fixed-depth
unconditional gate rates. No claim about arbitrary POMDPs or lab data.

Details in [PROOF.md](PROOF.md), proof boundaries in [CHECKS.md](CHECKS.md).

```sh
python3 -B endo.py > /tmp/endogenous-replay.json && cmp /tmp/endogenous-replay.json exact.json
python3 -B verify.py
sha256sum -c SHA256SUMS
```

Python 3.11+ and, for the second command, the pinned Lean 4.36.0
Linux x86-64 release binaries on PATH. No external dependencies.
