# When does the same memory survive another late question?

A bounded strategy-free realization result. One fixed database, arbitrarily
many successive requests, and overlapping rather than resettable tasks.
Each request names an edge. Take a fresh reading, seal the state, **then**
learn which endpoint is wanted. The next request may depend on earlier
answers. We count binary state bits at every seal, including the initial
one; no receipt, previous answer or source-dependent control tape is free.

* **Exchange criterion.** With binary facts and one useful binary read,
  the minimum is either the vertex-cover number τ or τ+1 (at least two
  bits are needed for a nonempty terminal pair). Which one is decided by
  the replacement survival of maximum independent sets, not by a search
  over encoders. The characterization still holds with up to f adversarial
  flips in 2f+1 adaptive binary replies **per request**.
* **Late failure at arbitrary depth.** If the allowed edges are the
  complement of a 2×k ladder, k≥2, the first ⌈k/2⌉ rounds fit in 2k−2
  bits. Asking even one more round needs 2k−1. For k≥3 every individual
  edge admits a locally tight successor.
* **The public context matters.** Those formulas let the controller see
  the sequence of public requests (never the old receipts). If even the
  last request is hidden and only the previous state and the new request
  remain, two or more rounds always cost τ+1 bits on a nonempty graph.
  A separate written note quantifies the public tag alphabet for two rounds.
* **Five-cycle at every integer packet width B.** With B bits per fact
  and B clean binary reads per request, the exact minima for one, two and
  at least three rounds are ⌈5B/2⌉, ⌈25B/8⌉ and ⌈10B/3⌉ bits.
  For B=1 this is 3,4,4; for B=24 it is 60,75,80. No large-block limit.
  The stable policy works indefinitely. Flagged erasures with a matching
  retry allowance preserve this packet result; the flip theorem above
  concerns single-bit facts and is **not** a packet flip theorem.

Read [PROOF.md](PROOF.md) for the game, the operational translations and
limitations, and [TAG.md](TAG.md) for the optional written corollary.
This is not an empirical result, universal environment theorem, assertion
of literature priority, or certification under unrestricted stochastic noise.

## Offline replay

Python 3.10+ standard library. Put the official Linux x86-64 Lean 4.36.0
bin directory first on PATH. No network, GPU, external data or Mathlib.

```sh
sha256sum -c SHA256SUMS
python3 -B exact.py | cmp - exact.json
python3 -B verify.py > /tmp/receipt-lean-replay.log
cmp /tmp/receipt-lean-replay.log lean.log
```

For portable shells that ignore nonfinal pipeline failures, run in Bash
with `set -eo pipefail`. The verifier checks both binary digests, compiles
from plain sources in a clean temporary directory using `--trust=0`,
treats warnings as errors, audits every named theorem for its dependencies
and checks each module with ordinary and `--fresh` leanchecker. Trust zero
does not mean no foundational principles: the checker allows only
propext, Quot.sound and Classical.choice. Source hashes here are
reproduction checks, not a software supply-chain guarantee.

| Module | Count | Kernel-checked scope |
|---|---:|---|
| Exchange | 37 | Boolean enumeration, tight fibers, lower and constructive upper, all finite horizons (`frontier`). |
| Ladder | 10 | Uniform two-row family, direct trimming/extension arithmetic, `ladder_frontier`. |
| Burst | 16 | Causality, discrepancy bijection, saturated transcripts, common selection, repetition and the exact outer-game boundary (`shielded_frontier`). |
| Hidden | 4 | No tight fiber can grow, shared decoder forces identical encoding, `needs_tag`. |
| Cycle | 21 | Integer inventory lower/upper inequalities and all-width online schedules (`cycle_frontier`). |

**Written, not kernel-claimed:** identifying physical-style read interfaces
with the finite games, zero-error randomization reduction, the stationary
limit, the no-tag upper and context count, the entropy-to-inventory
converse, real-to-rational reduction, and the flagged-erasure corollary.
In particular the inventory upper bounds are implemented by a common
coordinate policy; a different decoder is not chosen for each hidden input.

The finite CPU audit in `exact.py` is independent of Lean: all 35,960
four-word candidate fibers on C5 (80 readable, none survives the second
request) and 201,376 five-word candidates (none readable); all 128 causal
three-reply trees for a fixed source (32 legal transcript sets, 16 disjoint
pairs); direct exchange elimination on 2≤k≤40; full integer-inventory
distance DP at and one below each threshold for 1≤B≤8; constructive
schedule checks through B=4096. Only the proofs extrapolate beyond tests.
