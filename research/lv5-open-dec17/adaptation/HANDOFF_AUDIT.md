# Before replay: acquisition-gate checks

This is a predeclared **synthetic** transfer audit, not a blind hardware experiment. Its analytic target is a tagged-erasure protocol, one counted reference attempt per flagged packet, and a byte-/sample-independent finite toy seal. No existing data or trained parameters are needed.

## Fixed acceptance checks

1. **Hard safety.** At every tick including off-model and mislabeled traces, the actual initial debit plus paid reference attempts never exceeds accrued physical budget. Charge even a failed, erased, or falsely accepted attempt. Demonstrate the success-counting ledger fails using ten available units, five erased attempts, then a sequence of apparently useful ones. Do not count an after-the-fact energy monitor as a limiter.
2. **Clean statistical mechanism.** With a one-bit seal for a two-bit packet, enumerate every deterministic encoder, ordinary answer and planned repeat action at several truth-on-certificate rates. The exact lower convex envelope must be \(1/4-(q/2)\min(s,1/2)\). At \(q=1/2,s=1\) it must remain \(1/8\); substituting \(qs\) into the perfect-read curve wrongly gives zero.
3. **Selection negative control.** Two fixed ledgers with exactly 1,024 attempts, 512 true successes, no false certificates and 512 fallback errors: one concentrates success on errors; the other concentrates success on already correct fallbacks. At declared \(q=1/2\) the loss-model error must be \(-256\) versus \(+256\) despite identical marginals. The certification variable is the weighted shortfall, not the aggregate retry fraction.
4. **Cross-stage stress.** In a three-mode toy reader, run exact and noisy reports, one wrongly narrowed calibration, diagnostic corruption after the forecast draw, false accepted replies, correlated repeat outcomes and a high-drift out-of-class stress. No performance promise is applied to the falsely narrowed class. Predeclare the denominators and preserve signed weighted shortfall even when the average success count looks adequate. Nonzero fault counts are expected and must not be hidden by success-only logs.

## Report by actual world and retained context

- Physical quiet-time debit; real elapsed ticks; per-attempt price/upper bound; cumulative **longest-prefix** spending; intended, paid and refused counts.
- True-mode versus reported-mode pairs, flagged rate conditional on matched first arm (false alarms), unflagged rate conditional on unmatched first arm (silent misses), wrong accepted first replies conditional on all unflagged replies. Independent reference is needed to know these categories.
- Correct valid receipt, flagged unusable receipt and wrong valid-looking receipt per **paid** retry. Preserve the fallback answer that would have been emitted on erasure, even when the repeat succeeded.
- Conditional truthful-certificate evidence on the attempted action under the law actually tested, or the signed per-branch weighted shortfall. A random off-policy survey alone does not justify a conditional guarantee on selected attempts.
- Calibration confusion matrix, with actual debits and read interface attached to outcomes. A missed tag excludes a risk promise, not a budget debit.

## Hardware port gate (not executed here)

Before using the model on a sensor, either establish an enforceable per-attempt resource bound and an independent ground truth reference for the categories above, or keep the transfer marked unverified. Exact validity is not inferred from average energy, aggregate apparent receipts, or the agreement of two readings from the same latent failure. If repeat results materially change the next record, if the receipt adaptively edits the sealed label, or if choosing a first action reveals information unavailable to the forecast, a different model is required. Any reference or audit used during deployment must itself be paid/accounted; external truth labels in this replay are never given to the controller.
