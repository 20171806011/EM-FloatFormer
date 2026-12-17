# Two kinds of evidence about shared measurement errors

These are finite mathematical models with exact CPU replays and Lean 4.36.0
checks. They do not claim calibrated physical measurements or progress on
a specific GPU or language-model run.

- [When to calibrate on the second read](controller/README.md).
  Single-read marginals agree under fresh and shared faults. One controller,
  without learning the mode, uses the first receipt to decide whether to retry
  or spend the second acquisition on a known reference. Under the stated
  example and a per-history, per-task and per-mode expected budget of 1.5 reads,
  the optimal errors are 355/1952 (adaptive), 223/1184 (fixed command with
  optional stopping) and 241/1184 (prepaid batch). See the 147 Lean statements
  and the boundary between the rational kernels and written extensions.
- [How much paired lineage must a calibration audit retain?](lineage/README.md).
  Equal marginal error rates alone do not establish shared errors. In the
  deterministic 922-batch example with each marginal exactly 97.5% accurate,
  a zero-error test for at most one changed error location needs 922, 913,
  904 or 896 retained bits at 0, 1, 2 or 3 late matched lookups. Three
  precommitted lookups still require 919 bits. See the 79 Lean statements
  and the separately scoped covering constructions and sampling model.

A reference acquired through the sensor and an archive lookup with known
lineage are different resources. Neither result assumes that marginal
agreement can certify the joint law in an actual recording.
