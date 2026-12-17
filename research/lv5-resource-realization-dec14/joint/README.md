# Beyond singleton tests: the missing invariant is a weighted posterior staircase

This is the stronger joint-task extension of [the inventory law](../interface-synthesis/README.md).
Use the **same** memory, probe and read-only seed contract. A question
can now depend on **any subset** of the database, with arbitrary overlap,
and have arbitrary finite hidden-channel Bayes loss with continuous
optimal risk. Probe choices remain adaptive. The result characterizes
exactly when one compact linear program synthesizes an optimal single
controller in every calendar, including copies and restricted rereads.
It does not assume that a controller has been chosen.

**The separating test.** Two fair bits A and B. One task asks for A and
reveals B in the target exactly when A=1. Another always asks for A,
and an independent fair coin determines whether the target includes B.
Use log loss above the full-receipt reference. Every raw subset score and
every one-stage optimum at integer binary capacities agree. Nevertheless
require a later B answer to within 1/2 bit after rereading only A. With
one bit across the first seal the first task now costs exactly
**3/2 − h₂(1/4) ≈ 0.688722** bits, the second **3/4**. A single bit
storing A AND B witnesses the distinction. No new sensor noise, new
model fit or tuned parameter is responsible.

**The structure.** A test qualifies exactly when (i) its gain on every
raw subset is additive and (ii) its Bayes excess on *every joint posterior*
lies above the sum of weighted conditional entropies in decreasing-price
order. The second test cannot be dropped. Sufficiency comes from one
virtual continuation tape shared by all overlapping questions; necessity
from type compression and a sequence of later pinned side tests. A
seed-free packet theorem follows for integer packet gains.

Read [PROOF.md](PROOF.md) for the precise equivalence, proof, limitations,
and verification boundary. This is analytic and synthetic evidence only.

```sh
python3 -B joint.py > /tmp/joint-replay.json && cmp /tmp/joint-replay.json joint.json
python3 -B verify.py
sha256sum -c SHA256SUMS
```

Python 3.11+. Kernel replay uses the pinned Lean 4.36.0 Linux x86-64
release. No package installation, downloads or credentials.
