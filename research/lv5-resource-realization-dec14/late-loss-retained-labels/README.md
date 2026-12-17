# Exact retained-label count for late bounded decisions

This scoped model fixes a **world**, a **late task family**, and an
**error tolerance** before choosing a writer:

1. The world draws an observed binary posterior P and then a hidden
   Bernoulli state with probability P.
2. The writer sees P once and must retain one of M labels before the
   reader learns the loss table. The reader has no raw reread or extra
   surviving randomness; the writer may be stochastic.
3. Compare the reader's optimal risk with the optimal risk using raw P,
   uniformly over all finite loss tables with entries in [0,1].

For a uniform P on a centered interval of length L, the exact excess is
L/(4M²) over all bounded losses and L/(8M²) for unit hinges. Equal-width
bins achieve both, and even stochastic writers cannot improve them. This
gives the exact integer label budget for a prescribed error. For general
known one-dimensional laws the proof gives a quantile-bin reduction and
an exact greedy selector under an affine risk cap, not a complexity
bound for an unknown world. An explicit ternary uniform law separates
deterministic and randomized retention. The continuous density appendix
also derives sharp high-rate constants with a nonuniform example.

Read [PROOF.md](PROOF.md) and [DENSITY.md](DENSITY.md), and use
`sha256sum -c SHA256SUMS` then `sh verify.sh` with Lean 4.36.0 and
Python 3. The Lean results cover the named integer and finite-process
spine; continuous probability, optimality, and density asymptotics
are written proofs. This is neither a general POMDP theorem nor a
measured physical/energy or Qwen result. See the preceding
[posterior-stability analysis](../terminal-posterior-stability/README.md).
