# Joint Q2/Q10 check: a calibrated number can still answer the wrong question

**Candidate benchmark.** A later question asks for the signed change in physical carrier frequency of one of two labeled sources. The old receiver already observed both; the new receiver has a different sampling clock and unknown LO offset. The answer requires three distinct conditions: the selected old value survived in memory, the new measurement is converted to Hz using its own calibration, and it measures the requested source at the requested epoch. These are not substitutes. A frozen host does not need to do the spectral estimate in this first test; it needs to compose the typed calibration and subtraction or give the correct reason that it cannot.

## Small coherent setup and budgets

- **Before query:** in an old calibrated epoch, receive source A and B in independently identified slots, with possible true carrier values 200 or 220 Hz for each. Store a fixed-size cache. The old I/Q and old calibration reads are then inaccessible. A/B are source IDs, not labels inferred from the carrier. Old acquisition/calibration is a separate budget; no old re-read is allowed here.
- **After query:** reveal A or B and a particular current epoch. Allow one received target-tone observation and either one or two independently known reference-tone observations, all under the same fresh receiver's fixed rate and LO. Two references can be extracted from one simultaneous calibration window when instrumented accordingly, but they are **two independent scalar frequency observables**; the score counts them as such. The old epoch is not assumed to share their clock. Only the chosen target's current sample is allowed.
- **Truth:** the intended target value is an independently specified transmitter/source value at the requested epoch. In this analytic benchmark the generator assigns it and keeps it separate from the receipt; in a device experiment use source/clock provenance independent of the decoder and do not infer a token's identity from numeric agreement. The question is $V_Q-U_Q$ in Hz, not an absolute phase comparison across clocks.

If $d_i$ is normalized cycles/sample and $f_i$ a known physical frequency, the fresh clock obeys $d_i=(f_i-L)/F$. Using references 100 and 300 Hz gives $F=200/(d_2-d_1)$ and $L=100-Fd_1$. The newly observed carrier is $V=100+200(d_T-d_1)/(d_2-d_1)$. Calculate in a common physical coordinate **before** subtracting the retained $U_Q$.

## Crossed benchmark and exact falsifiers

Cross cache (full or erased before query), reference observations (100 only or 100+300), and receipt scope (fresh matching, fresh wrong-source, stale same-source). Keep the intended query and observation budgets explicit. The executable tests all twelve combinations for each of A and B; a numeric target answer is emitted only when all three conditions hold.

| Negative control | What is present | Why the requested answer is not identified |
|---|---|---|
| One fresh reference | Matched current A, full old cache | $F=1000,L=0,V=200$ and $F=1200,L=-20,V=220$ give the identical ref100 and target I/Q samples (normalized rates 0.1 and 0.2). Their desired changes from old A=200 are 0 and +20 Hz. The second reference at 300 differs (0.3 versus 4/15), which really breaks the equivalence. |
| Empty or difference-only old cache | Full calibration, matched current $V_A=220$ | Old vectors $(200,200)$ and $(220,220)$ even have the same old B-minus-A difference; desired A changes by +20 or 0 Hz. |
| Exactly calibrated receipt, wrong source | Full cache; calibrated current B=220 | A can currently be 200 or 220 with the same entire receipt. The correct status is “wrong source for requested target,” not +20 Hz. |
| Exactly calibrated receipt, stale | Full cache; calibrated A=220, but at a prior epoch | A at the newly requested epoch can be 200 or 220, so the same receipt supports both 0 and +20 Hz. Changed calendar time alone doesn't tell which. |
| Wrong operation order | Matched fresh complete data, full cache | Old 200 Hz at the old clock and new 220 Hz at the new clock both read 0.2 cycles/sample. The uncalibrated subtraction falsely returns 0. |

Make the second reference and receipt-scope controls pairwise identical in other bytes where possible; the synthetic one-reference example actually verifies equal analytic I/Q bytes. Keep accountable field identities, epoch/recency, and calibration verified separately. In the wrong-source and stale cells the checker may report the received carrier **as a diagnostic**, not as a requested current answer. “Fully calibrated” means the coordinate mapping of that receipt is settled, not that the received signal measures the desired physical variable.

A **different, independently justified** structural model can rescue a mismatched observation: if both sources are certified to share the same additive change at this epoch, $V_A-U_A=V_B-U_B$, a verified fresh B receipt can answer the A change by subtracting the saved B value. Caching only old A would not suffice then. This is the cache-side companion result; the shared-shift promise is intentionally absent from our wrong-source and stale arms. Two different sources or epochs producing the same apparent frequency is not evidence of such a promise.

## Exact cache and noisy clock boundaries

For $M$ possible independently variable old values per source, exact late two-source querying with arbitrarily matched, fully calibrated fresh readings requires and admits $M^2$ old cache states. Fix a common fresh value in all old histories. Any two distinct histories differ at a selectable source, and subtracting from that same fresh value distinguishes them. Thus the message must recover both old coordinates; for our binary universe this means two bits. Without the matched or calibrated fresh observation, even that exact old cache cannot distinguish the displayed worlds. This is why memory and fresh calibration both matter here without being interchangeable.

With certified normalized error intervals for $(d_1,d_2,d_T)$ and a positive lower bound on $d_2-d_1$ over their product box, an exact interval for $V$ is obtained by evaluating the affine numerator over affine denominator at the **eight** box corners. Every point of the box is a convex mixture of its corners, and the ratio is then a weighted average of their ratios with weights proportional to their positive denominators. The implementation abstains from a finite bound when it cannot certify separation; it does not assume independent noise merely because two timestamps or clocks differ. The small example with error ≤1/1000 cycles/sample on all three normalized estimates gives exact new-carrier interval [217.6,222.4] Hz; for exact old A=200 the change interval is [17.6,22.4] Hz, **only if** scope is matched. An accurate interval for a replayed stale B/A value is not a current A interval.

## Contract, truthful scoring, and reproduction

A real capture should log independent source/epoch binding, acquisition timestamp vs requested interval, calibrated reference frequencies, same fresh clock epoch across all three tone estimates, observed normalized rates and error bounds. If the two known tones do not share the target clock epoch, the algebra is inapplicable. Score the returned Hz value, source/time evidence, and reasoned abstention as separate outputs; an abstention for “no valid read” is correct in the ambiguity cells. Do not turn the synthetic cases into a claim of an empirical false-alarm rate or of model ability. The companion noisy-reference analysis can replace the exact same-source measurement with an IID-or-persistent fault channel; don't silently use IID repetitions from one reference lineage. This frequency task does **not** claim that two tones give a common absolute phase epoch across clocks.

    python -B benchmark.py | cmp - exact-check.json
    lean --version
    lean RevisionClock.lean | cmp - lean-axioms.txt

The program checks the 24 crossed cases (12 per late query), two exact acquisition-alias witnesses, explicit stale/mismatch counterfactual worlds, a difference-only cache collision, and rational corner-evaluated bounds. Five Lean 4.19 declarations passed on late-query injectivity, the unobserved-target obstruction, LO cancellation, exact numeric alias, and preservation of ratio bounds under sums. The continuous box argument and causal observation assumptions are written above, not formalized end to end. No `sorryAx`, recorded RF, new model inference or acquisition.
