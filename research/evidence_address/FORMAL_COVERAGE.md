# Exact scope of the Lean checks

The fresh-stage entry point is `check.sh`. It builds the actual pinned Lean/Mathlib
sources, prints each named theorem's full axiom dependencies, and fails on any
Lean error, `sorryAx` or `Lean.ofReduceBool`. `verify.py` additionally checks the
expected declaration set, every exit status and an explicit axiom whitelist.
Only `evidence/lean-final.log` is an accepted run. Earlier failed logs and their
matching source snapshots remain for audit; their generated `sorryAx` outputs
are rejected, never described as proved.

## New declarations: 39

`Core.lean` (9):
- Actual finite hit-address cardinality, with the encoder depending jointly on
  an arbitrary content type and the address; the capped fraction bound.
- Equality of complete real observation histories under the no-hit hypothesis,
  allowing an arbitrary history-dependent signal at the matching window.
- Pointwise domination of error indicators for the unconditional coupling.
- The concrete Boolean XOR counterexample to conditional independence.
- Arithmetic combination of the risk/memory/hit terms, the b<=M/32 constant
  bound and a scalar leakage transfer. The leakage transfer is not itself KL.

`RandomAccess.lean` (17):
- Actual sign scores, Hamming distortion, finite uniform bit-string averages.
- The exact product-source Rademacher MGF; Mathlib's cosh upper bound; the
  sum-over-codewords inequality even for a content-dependent selected message.
- Actual finite Jensen inequality, log-MGF optimization including B=1, and the
  full finite-source random-access distortion bound for arbitrary encoders.
- Finite alphabet-to-bit capacity and the linear zero-read cache lower.

`Search.lean` (13):
- An actual Gaussian-measure tail for the eight-read endpoint.
- The finite retained-set counting fact: losing a good true window requires
  enough false high scores; the corresponding scalar Markov fraction and
  phase union arithmetic.
- Actual log/exp phase and final-confidence schedules; integer batch rounding.
- Finite geometric and weighted-geometric identities, all-phase risk allowance,
  and fixed raw-call budget from the stated per-phase size/count bounds.

The entry also reruns the 6 inherited `GaussianProbe.lean` declarations, including
real Gaussian tail and density-affinity integrals. They are not new results.
Thus the final accepted log must contain **45** named axiom outputs. The only
allowed axioms are `propext`, `Classical.choice`, `Quot.sound`; the Boolean XOR
identity has no axioms. There are no newly declared axioms or native_decide proofs.

## Written connections, not end-to-end formalization

1. Construction and measurability of general adaptive Gaussian policies, shared
   and private random seeds, finite message kernels and the common-noise coupling.
   Specializing the finite cardinality/history lemmas and integrating them over
   the independent source/query/seeds/noise is proved in PROOF.md, not represented
   by one complete probability-kernel theorem in these files.
2. Converting randomized ghost decoders to fixed prediction words by conditioning
   on independent seeds and, optionally, A; then averaging the checked finite
   random-access theorem. No conditioning on a miss is used.
3. Distribution of a fresh Gaussian batch mean, reflection for the two-sided
   guard, the probability Markov inequality for the random false-high count,
   and the first-loss conditional union bound for the entire elimination policy.
   The finite ordering/counting and schedule arithmetic are checked; the
   measurable top-half selection program is written and reproduced in Python.
4. The integer recurrence n_l=ceil(L0/2^l), its stopping phase, actual grouping
   of N locations, and identification of the abstract summed budget with that
   algorithm. The ceil batch bound is formal. Representative integer recurrence
   cases are deterministic regression checks, not a general proof substitute.
5. The complete-transcript KL/Pinsker and bounded-loss TV transfer in the leakage
   extension. The inherited written proof and component checks are at
   `../resolvable_rank/PROOF.md` and `../resolvable_rank/Comparison.lean`.
   This round reuses that analytic statement; it does not expand the previous
   rank/interpolation work or pretend its operational connections are formal.
6. The asymptotic Theta interpretation and the refreshed-content/leakage
   countermodel probability assemblies. Their key information and tail
   ingredients are checked, but these are written corollaries, not new full
   Lean models of changed physical sensors.

These limits do not weaken the stated written hypotheses. They describe exactly
what the kernel checked and what remains mathematical prose. All simulations
are synthetic finite evidence, never physical recordings or universal proofs.
