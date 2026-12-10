# What was checked

## Reproduce

Python 3 standard library; Lean 4.36.0 with the pinned, built Mathlib checkout
at commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Put Lean on PATH.
The shell script gets an absolute LEAN_PATH via that Mathlib workspace,
compiles a new .olean with warnings as errors, and runs its kernel replayer.
No model, device, radio record, network feed or optional package is required
for the verification run.

~~~sh
python3 -B verify.py | cmp - EXACT.json
export MATHLIB_DIR=/absolute/path/to/mathlib4
sh replay_lean.sh | cmp - LEAN_CHECK.txt
sha256sum -c SHA256SUMS
~~~

## Lean 4 declaration scope

- Prefix and fixed-reply semantics, earliest-flip distinction (same
  genuine prefix before that flip), and a checked reduction realizing
  a chosen path with one persistent faulty physical wiring when
  the path never repeats a wiring.
- Injective reply vectors for each world; disjointness across perfectly
  decoded worlds; the finite sphere count and its specialization to
  actual persistent wiring faults; the 4-world/4-query, 8-world/5-query
  contradictions. Deduplicating and padding any valid decision tree, and
  the embedding of phase signs as physical worlds, are written proof.
- Exact five- and six-line reconstruction uniqueness over a commutative
  multiplicative group, logarithmic common-report alias with a shared
  physical fault, and the three-direct-line closure stopping certificate.
  The named normalized wires and compatible value/abstention rules are
  documented physically; no authority about actual metrology follows.
- A real-valued inlier median lemma and the $2\eta$ grouped RX upper
  bound. The explicit full common finite-error report is kernel checked
  for both worlds, and the two-target radius inequality is kernel checked.
  The separate four-line *partial* adaptive minimum uses the written
  tight-prefix count and direct finite enumeration; it is not claimed as
  its own complete Lean theorem.

The full log prints axioms for all 27 named declarations and includes the
actual module kernel replay. There are no admitted proofs or native decisions.

## Independent exact audit

The Python audit constructs all persistent report vectors before selecting
the first wiring, so the recursive solver cannot retrospectively edit an
output. It enumerates every allowable fixed subset and the unrestricted
adaptive binary minimax decision tree, conditioned on the chosen line's
actual observed bit. Untrusted-total and trusted-total cases have 56 and
24 allowed world + report pairs, respectively; the solver evaluates 713
and 227 adaptive subproblems. In the grouped fixture the RX-only optimal
adaptive cost is four, and there are exactly two four-wiring fixed sets
that guarantee it. The audit also verifies the conditional three-line
clean stop, four sharp bounded-error world pairs, 34,992 exact rational
median panels, and the shared positive-ratio alias.

These are synthetic constructions, not measurements of actual
independence, cabling behavior, real-world metadata, device tracking, or
improvement by an AI model on recorded radio.
