# Reproduction and checked boundaries

Python 3 standard library only. Use Lean 4.36.0 with the pinned built
Mathlib workspace at commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
No raw radio, device, model, paid call, or calibration feed is required.

~~~sh
python3 -B verify.py | cmp - EXACT.json
export MATHLIB_DIR=/absolute/path/to/mathlib4
sh replay_lean.sh | cmp - LEAN_CHECK.txt
sha256sum -c SHA256SUMS
~~~

Lean compiles the module into a fresh temporary directory with warnings as
errors, prints the axiom dependencies of all 27 named declarations, and
runs the kernel declaration replayer on the built module. This is not just
a print-only check or a native decision oracle.

## Covered in Lean

- Local legal continuation tables distinguish all pending codes in both
  models. The ordinary retransmission table admits only truly matching
  copies; the one-shot lower-bound table uses canonical left prefixes.
  The separate upper-bound projection checks why any genuinely opposite
  next receipt can reconstruct the previous side without storing it.
- An indexed recursive state shape models the complete snapshot and all
  higher pending candidates. Any distinct pair in that full shape has
  either an immediate differing answer or one common admissible receipt
  returning two different full, versioned answers. The result is
  parametrized by the local slot semantics, not enumerated for just a
  few burst sizes. Any decoder correct on these shared experiments needs
  an injective representation. Both closed cardinalities and fixed-bit
  lower bounds are checked.
- For the abstract received book, the inserted version is the only one
  that can newly complete; advancing and not advancing obey the exact
  latest-by-version predicate. Book insertion is commutative, and a
  complete version criterion with equal books yields the same version.
- XOR change exactly equals the parity of the two coordinate changes.
  The concrete indistinguishable no-version input and opposite final
  truths are checked, as is the generic equal-stamp collision in the
  wire trace. The local sense in which a missing-side audit filters a same-value replay without changing output is checked too.

## Written, and independently tested where finite

The stream implementation, exposure contract, embedding all canonical
profiles as legal timestamp-aligned prefixes, and equivalence between
logical state counts and optimally ranked storage are given in the written
proof. The Lean criterion reasons about the latest completed version and
the lower-bound tester purposely omits irrelevant allowed stale probes.
There is no claim of a verified wire authentication or replay prevention
implementation. The general fixed-field tag lower bound follows in prose
from the checked collision and injective tag alphabet requirement. The
optional externally unavailable unchanged audit bit is priced by the
written Cartesian-product argument, not added implicitly to the count.

Independent CPU code compares the two bounded receivers to a separate
unbounded literal-book oracle. It checks 96,808 arrival schedules and
575,336 prefix transitions, including all permutations through three
versions and explicit duplicate-insertion alternatives for bursts up to
two versions. It checks every abstract-state pair through 3 versions:
35,490 pairs, where 9,898 need and receive a single common legal test
receipt instead of an already different snapshot. The state counts are
directly enumerated at sizes 1 through 4. The exact delta scorer checks
that preserved facts never appear as writes, separately from the
observable latest-version tag. The code does not pretend to implement the
optimum bit packing or independently verify any instrument labels.

These are deterministic checks on deliberately generated protocol
worlds, not RF measurements, observed real-world independent trials,
AI model scores, or evidence that genuine receiver timestamps are bound.
