# Verification scope and boundaries

## Local reproduction

Use Linux with taskset, prlimit, Python 3.10+ (stdlib), Bash, GNU coreutils
and Lean **4.36.0**, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
No Lake project, Mathlib, downloads, credentials, training or GPU is needed.
With the toolchain already on PATH, or LEAN_BIN_DIR pointing to its bin:

    bash verify.sh --quick
    bash verify.sh --fresh

Both modes rebuild the local modules with one low-priority thread,
-t0 (trust zero), warnings as errors and an isolated temporary LEAN_PATH.
Both check the complete axiom reports and replay each named module separately.
The latter additionally replays the transitive environment from scratch.
The manifest excludes itself. No hardware-dependent timing is a result.

## Formal kernel

P4.lean has **42** named theorems. The class Machine Bool explicitly allows
a public clock in updates and readout; the state and current arrival are the
only other arguments to update. Values are 48 times posterior x, reports
are 192 times probability forecast minus 24. Thus 12,15,16,24,8 units
of error correspond to 1/16,5/64,1/12,1/8,1/24 respectively. The Lean
statements use rational reports and bounds. The main links include:

* first_distinct, reports_at_threshold, free_lb, free_ub, one_lb;
* collision, tie_lb_two, horizon_ub, horizon_tie (the finite-horizon
  witness even agrees across times through time two);
* clock_lb, clock_bins, clock_ub, clock_tie: the Lean witness uses
  **fixed** centered reports 16,32 and only the update uses clock parity;
* no_drift and reached: rather than assuming a limiting word, the clock
  lower bound repeatedly applies H then L from a reset and its mirror.
  Unless a finite obstruction is reached, a bounded sequence would grow
  by at least the positive constant 48−3r each cycle, in scaled units;
* pinned_lb, global_lb, stationary_lb, constant_ub, constant_global,
  constant_stationary, three_ub, three_tie, three_stationary.

P4Source.lean has **20** named theorems. Joint P4 and P4+ matrices are
scaled by 192, false and true respectively. P4+ uses the coordinate
u=64z−8, equal to 48x on corresponding histories. Raw history products
use newest letter first; future mass recursions use chronological order.
These are scaled by 192 raised to length. Key checks:

* stationary_rows, elements, initial, factor, total, stable, scale,
  equivalence and same_posterior connect the two observation kernels
  to the common recurrence, positivity domain and forecast coordinate;
* mass_pos, word_ratio and sharp establish all-word ratio bounds and a
  tight one-letter witness for the abstract likelihood recursion;
* raw_filter, raw_sum, identical_law, wt_pos, posterior and tied_iff
  establish stationary raw products, strictly positive word weights,
  their normalized posteriors and equivalent tie relations for all lengths.

The names and each complete #print axioms output are checked. Only
propext, Classical.choice and Quot.sound may occur. No proof placeholders,
custom axioms, native_decide or untrusted numerical oracle are used.

## Written implications and implementation checks

The presentation in ordinary probability units, real-valued controllers,
the identification of normalized finite kernels with a stochastic process,
the Lipschitz constants, and the translation between word order conventions
are written arguments, not a formal development of measure theory. For
arbitrary real reports the same inequalities work directly. Alternatively,
if a real controller beat a rational lower bound strictly, round each
readout down on one sufficiently fine rational grid. Uniform error increases
by less than the strict slack. Equal reports stay equal, and the updates
on labels need not change. A rational error budget still strictly below
the alleged lower bound is then available, contradicting the checked
theorem. Exact endpoint report identities for real-valued controllers
follow from the inequalities in README.md without a strict-slack argument.

The two independent Python files, their enumerations, hashes and shell
wrapper are not formally verified. exact.py tests every history through
length 7, 4096 finite tables and 96 finite lower witnesses; positive.py
tests direct integer matrix products. None of the finite runs stands in for
a universal proof. The 96 lower witnesses approach but never attain 1/12.
No active sensing, stochastic controller, learned dynamics, arbitrary
alphabet threshold, minimal alphabet, generic identifiability, or
verification of an older archive is claimed.
