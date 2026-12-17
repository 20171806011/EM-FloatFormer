# A predictive state is not automatically a paid causal controller

Known input–output tests give linear predictive residuals. They do not,
by themselves, give the state of a finite-memory agent interacting with
the actual world. This package separates three notions: a low-rank
predictive representation; a homogeneous positive *generator*; and
one online agent with paid labels forecasting the given system.

* **Exact certificate:** put one convex cell of observable residuals
  behind each allowed live label. The *same* intervention applies to
  all histories in that cell, and each paid response must carry the
  whole corresponding slice into one next label. A joint spent
  moment tracks hard resource costs through the response without
  assuming an old transcript or free private counter.
* **Sharp optimization from model + task:** a positive binary-state
  model with one optional pulse reduces exactly to a directed cut
  of a de Bruijn graph. The minimum common cap is
  **ceil(2^(m+1)/3)** live labels, versus **2^m** for prescribed
  always/never pulsing. At the checked tolerance with m=4 that is
  **11 instead of 16**, with a direct no-index label controller.
* **Two distinct obstructions:** in that binary model, exact
  forecasting after t old responses needs 2^t operational labels
  at the same clock even with later injective strictly noisy probes.
  A separate cyclic example has ordinary and nonnegative Hankel
  rank 3 but a homogeneous positive generator needs n states;
  only n+2 scalar forecast tests are needed to witness that gap.

Public phase is supplied, not an unpriced private register.
The raw response is input to the transition only, not to the
later decoder. We price labels at the settled seals; the proof
does not price the gates or workspace of computing a transition.
See [PROOF.md](PROOF.md), [CHECKS.md](CHECKS.md).

```sh
python3 -B positive.py > /tmp/positive-realization-replay.json && cmp /tmp/positive-realization-replay.json exact.json
python3 -B verify.py
sha256sum -c SHA256SUMS
```

Python 3.11+, pinned Lean 4.36.0 Linux x86-64 for kernel replay.
No downloads, measured experiments, private inputs or dependencies.
