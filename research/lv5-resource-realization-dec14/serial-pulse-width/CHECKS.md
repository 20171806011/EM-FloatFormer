# Verification boundary

## Exact Python, all bounded and dependency-free

- 2,004 rational interval-width and between-cylinder gap checks
  over positive transitions at four nearby rational lambda values
  and suffix depths 1 through 7. Certifies finite exact examples;
  the interval proof for all permissible lambda/tolerances is
  written.
- 819 checks of longest common suffix and maximal spent closure
  for all nonempty word subsets through depth 3, with nonuniform
  correlated spent, two replies, and a deterministic matched join.
- The actual two-, three- and four-bit controllers are simulated
  with immutable action/successor functions solely of live label
  and raw current flag. The harness (not the controller) maintains
  full actual histories and exact diagnostic probabilities. It
  exercises 80, 176 and 320 trajectories, including earlier
  old prefixes beyond the most recent suffix. All three width
  vectors, final identities and worst shared cost match.
- Exact Pareto frontiers for all 9+26 and 81+676 canonical
  incidences at depths 2 and 3 (shared cap 1 or 2). An independent
  direct initial-partition and unsplittable outcome-group oracle
  at depth 2 matches the frontier: 94 initial partition/action
  combinations per budget, 121 and 1,852 valid middle decision
  combinations. This is corroboration, not the proof of the
  arbitrary-width normal forms.
- Terminal-set oracle for depths 1 through 4 (1+2+23+6,695
  candidate sets with required loops, stops at first feasible
  per depth); cross-checks the optimal terminal bound and
  explicit realizations. The computation does not infer an
  asymptotic curve; the disjoint-cycle inequalities supply the
  matching lower bounds. The wider rotation-only inequality
  yields a weaker depth-3 bound, correctly recorded separately.
- Deliberate negatives: (i) width-only fake glue splits a
  first reply that must stay in one label; (ii) exact three-bit
  label table spends two on some branches, violating B=1
  despite each stage spending at most one. The exact check
  does not turn physical permits into claimed physical evidence.

## Lean 4.36.0 and checker

31 named statements in three scoped files, actual --trust=0
builds, warnings-as-errors, explicit axioms audit and independent
normal and combined --fresh checking. No admitted statement,
native evaluator shortcut or custom axiom. The axioms screen
permits only Lean standard propext, Classical.choice and
Quot.sound if present. Tool fingerprints and outcomes are in
the frozen replay log.

- Suffix.lean (9): exact commutation of observed-bit shift with
  all common-prefix agreement levels, singleton necessity at
  terminal depth, union and constant-spend upper bound,
  two-bit no-refinement core. Lean words list newest bit first.
- Ports.lean (9): port inclusion, outcome-shift and resource
  route soundness, compositional path invariant, terminal
  physical suffix and hard cost soundness, one-credit cut
  inequality and max-spend gate.
- Witness.lean (13): generic three-vertex avoidance
  obstruction, loop/two-cycle/three-path and four-cycle cover,
  depth-three lower bound via named concrete cycles, exact
  controller tables for depths 2 and 3 and deliberate paid
  branch accounting violation.

The affine forecast separation, max-attaining branch argument
under fully overlapping replies, abstract controller necessity,
normal-form redirections, all-clock acquisition argument,
spend-vs-action adaptation, general necklace lower and
depth-four written packing are **proved in prose**, not silently
credited as Lean theorems. A finite checked output is not a
physical validation or an unchecked claim about general models.
