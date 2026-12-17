# Reproduction and checked scope

No radio, meter, GPU, trained model, external inference, or non-stdlib Python
package is required. The source is a four-state synthetic fixture; its modes
are not natural independent field labels. Use Lean 4.36.0 and the pinned built
Mathlib checkout at fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

~~~sh
python3 -B verify.py | cmp - EXACT.json
export MATHLIB_DIR=/absolute/path/to/mathlib4
sh replay_lean.sh | cmp - LEAN_CHECK.txt
sha256sum -c SHA256SUMS
~~~

The runner checks the pinned version and commit, obtains absolute LEAN_PATH
via Lake, compiles with warnings as errors and a fresh output module,
then runs the Lean kernel declaration replayer on that module in a fresh
directory. The axiom audit is part of the output, not the only check.

## Lean coverage

- The source has exactly four possible worlds. The old/carry one-bit
  enumeration covers every Boolean map on them. The first action table
  covers all three options independently for each old message value.
- The legality checks express exact first answer compatibility and the
  condition that a new message cannot split a first-branch receipt atom.
  A capacity of two bits can retain every distinct available first receipt:
  there are at most four on the four worlds.
- Closed kernel checks, not native calls: all 16 first codecs, both public
  question identities, actions and legal rewrites for the divided capacity
  choices. Integer frontiers dominate every legal branch combination;
  different first-question branches share the same old codec. The full
  per-plan lower bounds use arbitrary nonnegative real weights and cast the
  exact integer count, not an approximate parameter grid. The three supported
  one-bit policies and the two attainment branches for each upgrade are
  verified on the actual code table.
- Exact values for both workload points, the strict inequalities on open
  intervals, and the two tasks' invariant single-question lower bound.
- Written bridge: the stipulated stream timing/metadata access, the
  information-cell reduction for unrestricted legal decoder effects,
  two-bit pre-seal plus two-bit carry exact-retention case, transition from
  weighted counts to expected charges, source-independent random tape
  argument, and the two-mode measurement realization. They are interface
  assumptions or shown in prose, not independently qualified measurements.

## Independent Python check

Explicit posterior groups are bucketed by actual received values on the
four source worlds (not using Lean's arithmetic-index representation).
Every one-bit old code is re-used for both first questions. The audit
enumerates 116 valid first-branch actions; across these it checks 1,008
legal one-bit updates and 10,688 two-bit update assignments. It also
checks all 256 pairs of one-bit rewrites after two-bit pre-seal access,
735 exact rational price panels (including zero prices/endpoints),
four orthogonal synthetic mode patterns, ordinary single-query caps,
and the six exact paired costs that determine the upgrade reversal.
No actual timelapse, energy, machine load, lifetime, or failure margin
is inferred from those integer checks.
