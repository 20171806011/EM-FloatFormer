# Exact memory for online handoffs

Two separate zero-error models formalize what can and cannot be handed off
between rounds. They do not claim that the formulas apply to a measured
sensor, RF trace, GPU host, or arbitrary partially observed world.

- [Recursive receipt reuse](receipt-reuse/README.md): the exact integer-bit
  bound is determined by a replacement rule on maximum independent sets of
  the request graph. A ladder family delays failure of the one-round memory
  optimum to arbitrarily late finite horizons. For a five-cycle with B-bit
  facts, the exact widths are ceil(5B/2), ceil(25B/8), and ceil(10B/3) for
  one, two, and at least three rounds. The information-theoretic bridge to
  the five-cycle inventory and the separate public tag-count lemma are
  written, not part of the 88 Lean theorem checks.
- [Reversible handoff](reversible-handoff/README.md): under a fixed public
  erasure schedule, explicitly priced returned receipts, and no independent
  throughput cap, a predecessor-count recurrence gives exact capacity
  feasibility. At each step taking the least erased width that meets the
  current capacity minimizes total erased width at every prefix. In the
  joint reset/flip example, three memory bits give an optimal long-run cost
  of 5/3 erased bits per step rather than 2 for two independent fixed slots;
  returned receipt bits are counted separately. These widths are not joules.
  The finite core has 48 checked Lean results; the growth extensions are
  scoped separately in the module notes.

Each directory contains a manifest, exact CPU replay and Lean 4.36.0
ordinary and fresh kernel checks, with verification boundaries marked.
