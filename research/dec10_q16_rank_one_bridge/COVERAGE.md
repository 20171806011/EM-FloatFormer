# Kernel and exact audit coverage

## Reproduce

Python 3 standard library and Lean 4.36.0, with the pinned built Mathlib at
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. No GPU, public downloads, real
receiver, host inference, or paid tool is needed.

~~~sh
python3 -B verify.py | cmp - EXACT.json
export MATHLIB_DIR=/absolute/path/to/mathlib4
sh replay_lean.sh | cmp - LEAN_CHECK.txt
sha256sum -c SHA256SUMS
~~~

The Lean runner compiles a fresh temporary module with warnings as errors,
prints the prescribed declarations' axiom dependencies, and runs the
kernel declaration replayer. No native oracle, assumed answer, or omitted
proof fills the checked declarations.

## Lean coverage

- Real 2×2 matrices with all four absolute entries at most one and
  determinant zero decompose into bounded rank-one factors, via the
  maximum absolute entry. The converse, exact diagonal-product support,
  realizability of every signed bridge, special zero-product case, and
  the box-without-rank-constraint are checked.
- Two true bridge reports share a bounded-error receipt iff their distance
  is at most twice the radius. Checked upper bound on every such pair's
  reciprocal-space distance, and exact attaining pairs under either noise
  regime, including the closed equality threshold. The signed-product
  version reconstructs two actual bounded physical factor tables compatible
  with the same report; the absolute error of any single common answer
  is at least the half gap. The concrete 1/2-diagonal comparisons are checked.
- A shared multiplicative scale propagates along every nonzero calibrated
  bipartite path. The component sign flip preserves all existing qualifying
  values and magnitudes, but changes a nonzero crossing. A zero read forces
  a zero factor when its other end is nonzero.

**Written scope:** complete general graph feasible ranges and arbitrary-scale
factor consistency; how the signed midpoint decoder attains the local
conditional minimax value from the exact closed feasible set; interpretation
of perfect old axes and a single noisy new read; typed experimental contract
and its limitations. They are not gauge, phase-stability, or metrology
claims about the source of any public RF recordings.

## Independent exact audit

The rational Python audit constructs bounded concrete factors for extremal
worlds, rather than assuming every legal pair is physically reachable. It
checks 980 noise panels, 230,216 compatible bridge-value pairs, and 33,467
factorization instances with repeated endpoint cases allowed. For the
general graph it checks 1,392 distinct observed-graph/target cases with
constructed extremal witnesses, and confirms that 20,000 generated
world-point checks satisfy their feasible sets. It separately verifies the
nonzero reverse bridge, same-component no-gain reference, raw connected
zero graph with a free missing cell, and a forced zero. All quantities are
exact synthetic arithmetic and are not independent empirical samples.
