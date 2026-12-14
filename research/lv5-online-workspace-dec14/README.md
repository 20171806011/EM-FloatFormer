# Online workspace is not terminal memory

Two independent finite-model studies. Neither uses physical measurements, purports to cover general POMDPs, or accounts for interpreter RAM, transition-circuit complexity, or energy.

- [Encoder workspace](encoder/README.md): With delayed noisy threshold questions, the same error goal at 32 levels and three coordinates needs 14 peak inter-packet bits with a two-bit terminal cap, but only three peak bits with a three-bit cap. The arbitrary fixed-dimension law and probability assembly are written; selected finite and counting lemmas are kernel-checked.
- [Decoder workspace](decoder/README.md): Equal offline Bayes error, equal complete isolated-cut risk/width curves, and equal exact online width do not imply equal approximate online width. At a 14% error target, a pinned-layout controller uses 30 bits; the rolling layout needs at least 41. These bounds are not exact finite minima; the probability and asymptotic assembly are written.

Both cases constrain what a *single* causal program can do. Neither only optimizes a prescribed encoder or decoder. The proposed reusable questions are whether multiple histories admit a common low-regret continuation, whether transitions preserve that compatibility, and whether repeated demands on one label can be bounded by a common frame or packing inequality. Gaining a good controller establishes an upper bound; transferring the lower bound would require showing that a new interface gives no materially stronger observations for the same resources.

Each directory has its own frozen manifest and standard-library CPU replay. The Lean verification is scoped in each README: 77 and 164 named results, respectively, trust-zero builds and ordinary/fresh kernel replay. The frozen parent is `4c2d3e7aa939e0813481870568b1563accb966f9`.
