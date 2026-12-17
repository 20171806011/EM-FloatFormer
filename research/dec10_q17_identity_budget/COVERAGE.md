# Reproduction and evidence levels

This is a synthetic RF contract and exact finite mathematics. No model, new
capture, raw public RF download, operational emitter action, or user-specific
trace is needed. The integer analogue has four fixed orthogonal columns and
three anonymous receive weightings, with fixed zero between the two bursts.
Its permutations are constructed worlds, not independent real recordings.

## Reproduce

Python 3 standard library only. Use Lean 4.36.0 and the Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with the imports built; point
`MATHLIB_DIR` at that checked-out, built Mathlib workspace (the runner invokes
`lake env` there). No optional GPU or cloud usage.

```sh
python3 -B verify.py | cmp - EXACT.json
export MATHLIB_DIR=/absolute/path/to/mathlib4
sh replay_lean.sh | cmp - LEAN_CHECK.txt
sha256sum -c SHA256SUMS
```

The Lean script compiles this module with warnings as errors into a fresh
temporary directory and then invokes Lean's kernel declaration replayer
`leanchecker -v IdentityBudget`. The committed log lists the axioms for each
named theorem. No proof is admitted, outsourced to native code, or reconstructed
from a plot.

## What is kernel checked?

- Both injectivities of the attachment permutation (fix old or fix late).
- The exact leaf invariant for **arbitrary adaptive probe trees**, including
  result-dependent branches: equality of transcripts is equivalent to
  agreement on every used subset along the first true path. Equality of this
  sequence is equivalent to pointwise signature membership. The complete
  fibre is equivalent to all within-class permutations, so its size is
  precisely the product of class-size factorials.
- Finite success counts: both column and row bounds, their sums over the
  uniform table, and their specialization to leaf products in the actual
  probe tree. The theorem parametrizes a lower bound for every leaf's
  factorial product rather than assuming a fixed nonadaptive path.
- Equal sizes of the fixed old/new pattern fibres, and the unique correctly
  represented old state for every selected pattern and arbitrary true late
  state. Strict discrete balancing step donating one item from a larger
  class to a class whose size is smaller by at least two.
- Reversing the lookup: two distinct old states have a named receipt under
  which no single answer can succeed in both, even with two different
  late permutations and even if the chosen slot is arbitrary. Correct
  positive magnitude guard for a single independent mark.

**Written proof (not an end-to-end Lean theorem):** conversion of the per-path
`s,t` hardware budget to counts of singleton and binary-signature classes;
iterating the balancing step and translating it to the closed form;
selecting exactly the desired number of pattern representatives; interpreting
the normalized counts as independent-uniform success and using randomized
slot relabelling for the worst-case equality; exact reverse 3-source upper
bound and implementation; continuous-time RF fixture, midpoint necessity
and physical calibration requirements.

## What is independently enumerated?

The Python script does not call Lean or use the target formula as a decoder.
It checks 127,894 integer class compositions, 220 adaptive leaf-budget
calculations, and 629,271 explicit constructed world-pair evaluations of
the fixed codec; sizes may recur across budget cells. For $n=3$ it also
enumerates all 203 unlabelled partitions of the six possible old states
and solves terminal reports by directly maximizing fully correct pairs
on each transcript. The latter computes both directions of one singleton
lookup and the mixed forward budgets on the actual permutation table,
not just a sum of conjectured residual sizes. The two explicit
three-source policies have `[2,2,2]` and `[2,1,1]` correct pairs per
old message across the possible returns. The integer wave fixture verifies
one passive transcript for 576 worlds, 24 distinct matchings, exact anonymous
mode extraction, and all 384 lawful named-mask reports. No source-identification
claim is made for any archive.
