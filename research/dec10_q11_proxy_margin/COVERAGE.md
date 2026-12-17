# Exact rationals, scalar metric theorem, and what remains unmeasured

## Reproduction

Python 3 standard library only. Lean 4.36.0 with built Mathlib at
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. No archive, native packet,
raw RF file, model, paid call, or hidden holdout is required.

~~~sh
python3 -B verify.py | cmp - EXACT.json
export MATHLIB_DIR=/absolute/path/to/mathlib4
sh replay_lean.sh | cmp - LEAN_CHECK.txt
sha256sum -c SHA256SUMS
~~~

The runner compiles the module with warnings as errors to a fresh
temporary directory, prints the axiom dependencies of all 27 declarations,
then uses the Lean declaration replayer. No native decision oracle,
assumed measured score, or print-only proof is used.

## Kernel scope

- For a finite nonempty panel with a real scalar and a pseudometric,
  the explicit lower-endpoint McShane envelope is Lipschitz with the
  stated bound. A proxy-only extension exists exactly when **every**
  directed interval/metric inequality holds. The companion finite sup
  result is the exact minimum uniform scalar approximation radius.
  There is no independent noise or density assumption in either result.
- One compatible interval cannot reject this class. A single directed
  legal pair can when the certified margin is violated. The required
  bound for a positive-distance pair follows from the divided interval,
  while a zero-distance conflict has no admissible slope. A trusted
  upper bound on distance gives a one-way safe rejection.
- An injective proxy can reproduce any reader on the legal support
  without a slope cap; a truly matched proxy cannot yield two different
  exact outputs. Equality of complete effective input precludes any
  deterministic change, and input factorization through proxy preserves
  that factorization at the output. An output threshold can hide an
  actual scalar change, which is separate from input nonvisibility.
- The fractional example's strict and closed-error cases, minimum
  necessary slope-three lower bound, exact steeper proxy, masked coarse
  outputs, and a synthetic producer's visible-versus-erased phase checks
  compile in the same kernel module.

**Written scope:** which real fields count as exposed, how to qualify
instrument/control/producer linkage, how an actual frozen API would make
the same-call score available, and why that evidence measures only
functional behavior on the pair. No implementation/mechanism attribution
or unverified Lipschitz bound for an actual hosted model is obtained.

## Independent exact Python

The interval result is tested with an independent negative-cycle/difference
constraint construction (not merely a second implementation of the
envelope). There are 29,160 finite interval cases, 7,458 feasible cases,
1,080 minimum uniform error cases, and 268,488 extension pair checks,
including repeated or identical numeric proxy cells. The coherent
two-window fixture checks actual rational signed and unsigned renderings,
shifted but same-label scores, the closed-boundary countermodel, and the
full context kept equal. These are constructed arithmetic cases, not
independent RF records or neural calls.

No previously frozen benchmark is repurposed as a held test here.
The original native stop and the missing source-to-effective-input/truth
receipt remain separate from this synthetic result.
