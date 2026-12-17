# How reset coupling changes the price of forgetting

A two-call planning theorem, an exact CPU solver, and Lean 4 proofs.
This is a **decision problem**, not a finite-sample identification test
or a physical experiment.

## Main result

Suppose a stored binary history faces one late request for an arbitrary
coordinate. A sensor reads that bit, or a known zero, through a fault
that may erase or invert it. Each call costs one; a pilot is not free.
There are at most two calls. A **single** old encoder and causal rule
must work for every history, late coordinate and hidden law.

Two families have the same one-call distribution, the same erasure
persistence interval [1/4,1/2] and the same inversion persistence
interval [1/4,3/4]. In the first, the two persistences rise together;
in the second they move in opposite directions. At maximum allowed
error 9/50:

| Family | Necessary and sufficient old memory for m bits |
|---|---|
| Rising together | m bits below 8,243/6,300 expected reads, zero bits at and above it |
| Opposite | m bits even if always allowed both calls |

At an allowance of 29/16 the optimal unresolved-bit errors are
1235/7168 and 47/256. On the rising path, after a loss retry data;
after a display spend a pilot with probability **48/187**. The worst
law is strictly inside the parameter interval. Treating the endpoints
as exhaustive predicts 48/191 and is wrong. Minimizing regret relative
to a matched-budget law-aware controller instead gives 189/382. No
mode identifier is available to the actual controller.

[Proof and model](PROOF.md) gives the 15-variable reduction for all
exchangeable two-call sensor laws, the single-duty reduction in a
specified cone, the sharp regret formula, the old-memory theorem, and
the explicit curved examples. [中文简报](SUMMARY.zh.md).

## Run the planner

Python 3.11+ standard library. No network, external packages, sampled
signals, optimizer library or GPU.

```sh
python3 -B plan.py example.json
```

Input:

* `profiles`: one binary string for each possible old history, giving its
  true answers in task order. The controller never receives this string
  after locking the name. Deduplicated profiles are fine.
* `tasks`: each has `cap` (absolute expected number of calls) and
  `epsilon` (maximal permitted error). Use integers or quoted rational
  numbers such as `"9/50"`; do not use floating point.
* Specify either `vertices` or `path`. Each vertex is the upper triangle
  `[EE,EC,EF,CC,CF,FF]` of a symmetric law as **cell probabilities**,
  with off-diagonal cells counted twice in normalization. The planner
  covers their entire convex hull, not arbitrary physical interpolations.
  The margins must match within each task, clean at least as likely as
  inverted, dropout strictly between zero and one. For `path` use
  `"rising"` or `"falling"` as defined in §6, with cap in [1,2].
  These paths are continuous and are **not** endpoint hulls.

Output:

* `name_by_input_row` is the one pre-lock encoding map; actual name
  count and bit width are `old_names` and `old_bits`. A hard task uses
  `hard_answers_by_name`, indexed by the old name and by its position
  in `hard_zero_based`, with no sensor calls. All soft tasks use their
  common `flow` regardless of the old name.
* `ambiguity_certificate` covers the unresolved case even when a task is
  hard; its cost is **not** an instruction to spend calls in a known
  cell. Section 2 explains how to execute a flow. All coordinates are
  unconditional branch dispositions or signed response masses, not
  observed probabilities conditional on knowing a mode.
* The exact rational simplex maximizes worst advantage. It checks the
  primal, dual and equal objective values, and replays the resulting
  flow on both truths. For the curves it checks the candidate's complete
  quadratic minimum plus a dual bound from a single supporting law.
  `vertex_weights` or `support_weight` and `expected_cost` in the dual
  are proof multipliers, not information sent to the controller.

In [the example](example.json), tasks 1 and 2 (zero-based) are hard.
The full 16 profiles require only 4 names, or 2 bits. Making the two
hard tasks identical reduces this to 1 bit. Task 3 independently
reproduces the earlier shared/fresh-frontier error 355/1952 as a
regression, not a new result.

## CPU and kernel replay

```sh
sha256sum -c SHA256SUMS
python3 -B plan.py example.json | cmp - example.output.json
python3 -B exact.py | cmp - exact.json
python3 -B test_plan.py | cmp - planner_checks.json
# Put the official Lean 4.36.0 Linux bin directory first on PATH.
python3 -B verify.py > /tmp/robust-switch-lean-replay.log
cmp /tmp/robust-switch-lean-replay.log lean.log
```

* [exact.py](exact.py) enumerates both no-read guesses plus
  2 × (2 + 2 × 8)³ = 11,664 trees starting with data or a pilot.
  Direct evaluation over both truths and nine noise cells matches the
  projected signed score and cost for 15 kernels, 174,990 law/tree
  pairs. It checks 122 exact dual supports, a 289-point independent
  reset construction and a 67-point rational spot audit of each curve
  at 9 budget settings. Grids do not stand in for the interval proof.
* [test_plan.py](test_plan.py) separately groups raw decision trees
  by the six upper-triangle coefficients of their reward and cost.
  It checks the planner on 160 finite cases (ten distinct margin
  triples, singleton/four-law sets, eight caps), 42 curved cases and
  six rejected invalid inputs. For each case a dual mixture and price
  from the planner are tested against **all** raw trees and against the
  written priced formula. The 153 distinct folded pairs lose no support
  functions under symmetric laws.
* [verify.py](verify.py) pins the SHA-256 of Lean and leanchecker,
  compiles all eight modules in a clean temporary directory with
  `--trust=0` and warnings as errors, checks every named theorem's
  axiom report against `propext`, `Classical.choice`, `Quot.sound`, and
  runs ordinary and fresh kernel replays. Fresh replay rechecks the
  dependency closure and can take much longer than compilation. The
  verifier rejects placeholder declarations and native decision shortcuts.

### What is in the kernel

104 named theorem declarations including helpers; not 104 discoveries.
Rational probability semantics throughout, including signed response
masses, costs, and private mixing. A mode can be any element of the
declared rational admissible set, not necessarily a finite grid.

| Lean source | Result |
|---|---|
| [Operational](Operational.lean) | Commands, receipts, signed branch mass, pair reduction, pointwise same-policy lift, `flow_iff` |
| [SignedCube](SignedCube.lean) | All-kernel full-budget signs, singleton value and necessity of two contrasts |
| [Budget](Budget.lean) | Pilot-first and skip accounting, common projection, `exact_switch` |
| [Regret](Regret.lean) | Matched-cost comparator, supporting laws, `sharp_regret` |
| [Memory](Memory.lean) | Common encoder/table iff hard profiles separate, full-history reference |
| [Witness](Witness.lean) | Independent flags, recovery, collisions, finite signed cutoffs and endpoint memory |
| [Interval](Interval.lean) | Full rectangle lies in the cone, continuum optimum and regret at 29/16, all-cap `sharp_memory` |
| [Smooth](Smooth.lean) | All rational budgets from one through two, interior saddle and endpoint error |

**Written, not Lean.** Interpreting randomized physical questions as
the specified finite branch-mass syntax, extending algebra to arbitrary
real probabilities, compact-set minimax/LP duality in (4) and (5), the
continuous-dimension lower bound via the circle, explicit counting of
the profile image in bits, and CPU code correctness. All concrete
memory separation thresholds, including the equality case and the
necessity of injectivity below the threshold, are machine checked in
the rational model. Neither calibration adequacy nor empirical validity
is asserted, and there is no claim of a universal LV5 theorem.
