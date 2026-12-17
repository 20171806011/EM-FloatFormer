# Preregistered synthetic paid-audit checks

No field records, previous blind data, or external systems. The graph of faulty and honest synthetic laws is fixed here before running. This arithmetic/implementation replay is not evidence of real fault frequencies or an empirical verification of the stated confidence coverage.

## Budget and sampling

- First 128 ticks are quiet; primary calibration costs 4 units. A primary reference opportunity occurs every third operating tick (one unit); first accepted values occupy the other ticks. Primary credit accrues at 1/3 per calendar tick.
- A separate audit account accrues at 1/4 per calendar tick, one unit per blind truth check. Nominal probabilities are 1/8 on paid repeats, 1/16 on first accepted values or 1/8 after a found fault. On an unaffordable audit the probability is written as zero, not replaced by the desired chance. A predeclared support-hole control excludes half the paid attempts; an oversubscribed control accrues only 1/64 per tick.
- Freeze the ostensibly delivered answer, receipt validity and fallback before drawing the audit coin. The auditor sees truth only if the audit is paid. The test harness retains actual scores solely to verify implementation off-policy. Where previous audits affect behavior they may only change future observations.
- Use centered inverse-probability totals, dyadic variance stitching with conservative integer-log/square-root arithmetic, support-width terms for zero propensities, and a separate zero-detection upper bound for rare false accepts. Record all prefixes, not just the final acceptance status. A one-sided null boundary for the conditional \(q=1/2\) premise uses the number of paid attempts, including those with unusable replies. Error allocations in this replay: six stitched tails, two zero-detection bounds and one \(q\)-null boundary each get 0.005 (total 0.045 per run).
- Illustrative tolerances: signed weighted shortage at most 1/10 per paid attempt, falsely accepted certified references at most 1/11 per apparently valid paid receipt, wrong silent first answers at most 1/16 per first accepted value. Pass requires upper bounds below thresholds on nonempty declared support; lower bounds above thresholds reject; otherwise report inconclusive. Reject the conditional \(q\) premise if the shortage lower bound crosses the separate stochastic null boundary. Do not infer this premise from a passing prefix.

## Fixed stress cases

Seeded paths use source seeds 81001 through 81007, with distinct audit RNGs. The first six execute 131,072 post-setup ticks; the oversubscribed stress executes 32,768.

1. Healthy reference with truthful return rate 1/2, independently of fallback error; silent first error rate 1/128.
2. Same marginal reference return rate of exactly 1/2 but truthful returns only on an already correct alternating fallback; target requires a weighted-shortage and conditional-premise rejection.
3. Truthful return rate 1/2; after the untruthful branch, false acceptance with chance 1/4. Target is a certified false-accept rejection, separately from the truthful-rate premise.
4. First accepted values have hidden errors with probability 1/5. Target is a silent-error rejection.
5. Past audited errors can influence the next fallback process, while the current audit is still blind and current truth receipt is independent. Checks should not require IID traffic.
6. Half the repeat attempts have zero audit support. Missing-target upper endpoints must include their allowed damage; do not pass the complete gate.
7. Oversubscribed audit design: entitlement remains pathwise safe despite forced zero probabilities. Statistical uncertainty is an expected outcome, not a bookkeeping exception.

Independent exact checks: enumerate adaptive positive-probability audit paths at short length including different signs of error and path-dependent propensities; the score must remain conditionally centered. Enumerate all simple random audit subsets of two out of five, checking fractional first-order inclusion. Finally exhibit two histories with the same chosen-success audit log and differing unused fallback errors, plus the all-selection path obstruction to strict positive probabilities below distance to the hard cap. These controls and preregistered criteria are never replaced by a post-hoc equivalent-looking metric.
