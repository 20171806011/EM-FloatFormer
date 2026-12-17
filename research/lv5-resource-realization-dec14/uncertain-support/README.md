# Evidence before a safe write

Two worlds can have the same old and required final answers and
individually admit one-table-at-a-time revision, but the **safe order
of writes** can disagree. This note closes an exact joint frontier
in a model of uncertain order constraints. The paid evidence phase
cannot secretly change live tables, and the later writer receives
only its finite retained label.

* **Unknown support.** Join the constraints of all still-plausible
  worlds. Its strongly connected components must cross together.
  Their precedence gives necessary and sufficient legal batches,
  even if intermediate beliefs were otherwise unrestricted.
* **Exact resource tradeoff.** On a forest let d be the fewest
  edge cuts making every piece fit b writable tables. With h
  orientation reads, independent erasure, and K saved continuation
  labels, the best probability of completing under hard safety is
  the probability of at least d successful reads times min(1,K/2^d).
  A single controller attains both factors together.
* **Strictly noisy, full-support reports.** No finite transcript
  eliminates a possible orientation. If numerical risk is allowed
  instead of hard safety, one immutable binary noisy report per
  edge gives optimal safe-completion probability
  (1−p)^min(d,h)·2^−max(d−h,0). The optimal value needs exactly
  2^min(d,h) continuation labels. Arbitrary posterior reliability
  is evaluated by one weighted tree partition.
* **Positive Bayesian bridge.** The same obstruction holds with
  positive old and new laws, a strictly noisy update receipt, and no
  permitted change to protected inversion-event probabilities, if
  there is exactly one write available per mutable table. It does not
  rely on a zero-probability modeled endpoint.

See [PROOF.md](PROOF.md) and [CHECKS.md](CHECKS.md). All tests are
analytic or synthetic, not empirical RF results.

```sh
python3 -B unknown.py > /tmp/uncertain-revision-replay.json && cmp /tmp/uncertain-revision-replay.json exact.json
python3 -B verify.py
sha256sum -c SHA256SUMS
```

Python 3.11+, with the pinned Lean 4.36.0 Linux x86-64 toolchain on
PATH for kernel replay.
