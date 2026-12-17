# Which sensor tasks admit an exact inventory law?

**A strategy-free, finite-horizon result with positive error and a sharp converse.**
What must cross a memory bottleneck if the agent can decide which facts to
reread, different facts are tested at different future dates, and each
stage has separate access, read and memory limits? There is a recognizable
class where **one flow on a graph of size linear in facts × stages** gives
the complete answer. It is not necessary to search over controllers,
partitions, codebooks or probe trees. The same sampled schedule handles
all tests, with hard budgets in every realization.

* Facts are independent uniform q-ary **stored sensor receipts**. An agent
  can access only the permitted addresses, with adaptive choices. A reread
  returns the same receipt. Targets may be noisy even relative to the
  receipts. Questions are late, singleton, and not fed back into the
  calendar. Performance is expected loss for each question separately.
* Let g be posterior Bayes risk in excess of the affine full-receipt
  baseline, Δ its value under the uniform prior, and h entropy in q-digits.
  The raw inventory law holds for **every** such calendar exactly when
  **g(μ) ≥ Δ h(μ)** at every posterior. The best universal factor on
  normalized excess risk when this fails is the reciprocal of
  inf g(μ)/(Δ h(μ)), possibly infinite. A sharper one-letter nonlinear
  guarantee is also tight in the large-block limit.
* With log loss, the law holds for a noisy sensor that reports one random
  member of a hidden r-subset of a q-symbol alphabet, 1 < r < q. The
  report neither identifies the hidden target nor serves as an erasure
  flag. On a binary alphabet the criterion instead characterizes
  erasure-equivalent target channels. Crossover 1/4 already admits an
  explicit 15-to-11-bit nonlinear gain over any raw schedule.
* This replaces a prescribed strategy by **necessary and sufficient
  deadline cuts**, including the probe decision and the same online
  controller. The bridge is a posterior-repair argument: at a cut,
  different coordinates may be charged to different future deadlines,
  but all deadlines must use the same acquisition probabilities. No
  separability of coded memory is assumed.
* The scope matters. Unknown public branching before the next probe can
  reward parity, even at zero error. No claim for arbitrary interactive
  experiments, measured devices, fresh independent reread noise, or
  controllers required to pay for a public clock or immutable seed.
  In particular this is not a claim that a general LV5 target was reached.

See [the derivation](PROOF.md) and [verification boundaries](CHECKS.md).
Relative to the [earlier zero-error handoffs](https://github.com/20171806011/EM-FloatFormer/tree/4c2d3e7aa939e0813481870568b1563accb966f9/research/lv5-recursive-reversible-handoff-dec14),
this adds positive tolerances, arbitrary per-stage address permissions,
a channel/loss criterion and a sharp price for breaking that criterion.
It does not subsume their adaptive public request graph or their
reversibility and disposal requirements.

Offline replay from this directory (Python 3.11+; second command also
requires stock Lean 4.36.0 x86-64 Linux binaries on PATH):

```sh
python3 -B exact.py > /tmp/receipt-flow-replay.json && cmp /tmp/receipt-flow-replay.json exact.json
python3 -B verify.py
sha256sum -c SHA256SUMS
```
