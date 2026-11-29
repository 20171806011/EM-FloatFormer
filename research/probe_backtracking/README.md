# Noisy probes that can recover from wrong turns

Baseline: 468a5379bf9cf2fbaa841360d5e42398ec82e0d2.
Independent branch: research/phase2-probe-backtracking.

**New fact:** in the specified internal-node Gaussian probe dictionary,
fixed noise tau>0 and deterministic call budgets, uniform leaf confidence
delta costs Theta_tau(log N+log(1/delta)). One legal probe batch per round
suffices, including recovery from wrong subtrees and virtual-chain checks.
The same order controls worst-mechanism expected linear-patch risk on the
full continuous task cube. This is a specialization of noisy-search ideas
to the repository's exact legal dictionary and counted budgets; no universal
learning/LLM guarantee or claim of inventing noisy search is made.

**A small certified instance:** N=1024, 54 physical Gaussian calls,
same 10-bit shared patch index and unchanged sample cache. Adaptive
expected patch loss is <0.183677, while EVERY preselected 54-call policy
has uniform-prior mean loss >=915/1024 (~0.893555), even if given arbitrary real weights.
The six CDF envelopes were independently enclosed using exact rational
Machin/alternating-series arithmetic. The 18-round lower-mass certificate
is separately checked by Lean using per-edge product/remainder witnesses.
The analytic CDF and operational correspondence remain explicit written
steps; there is no end-to-end Lean claim.

This excludes the old extra log log N factor as a necessary cost of this
dictionary. It also excludes stopping at the first leaf as a generally
safe implementation of the recovery argument: a positive-probability
wrong-leaf-then-recovery trace is included. It does NOT remove the previous
finite-Gaussian impossibility of certainty-level safe gains in every task
direction. Expected transfer and all-direction certainty remain distinct.

* [THEOREM.md](THEOREM.md): model, actual one-batch policy and full upper proof.
* [LOWER.md](LOWER.md): ternary capacity, Gaussian affinity/KL confidence
  lower and continuous-task risk connection.
* [FIXTURE.md](FIXTURE.md): exact 54-call certificate, including all tails,
  root stays, sibling/other wrong chains and independent CDF enclosures.
* [FORMAL_COVERAGE.md](FORMAL_COVERAGE.md): actual kernel coverage and missing assembly.
* [VERIFICATION.md](VERIFICATION.md): commands, versions, numerical evidence and failed attempts.
* [NEXT_TASK.md](NEXT_TASK.md): a falsifiable question about the joint noise/confidence cost.

Reproduce from the repository root:

```bash
bash research/probe_backtracking/check.sh /absolute/path/to/pinned/mathlib4
python3 research/probe_backtracking/certify_fixture.py
python3 research/probe_backtracking/check_backtracking.py
```

The earlier two-test prototype is retained as check_two_test.py with its
own diagnostic receipt, not confused with the final exactly-qT controller.
No original A2 sensor, cache, polynomial reader or old research branch was
modified; calibration remains a separate specified global-mechanism oracle.
