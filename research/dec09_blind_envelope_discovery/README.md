# Q1: a 90% centered detector can be a 0.9% blind localizer

A detector asked to inspect one externally supplied window and a detector asked to discover a weak, brief event anywhere in an uninterrupted record do not face the same statistical problem. With the same **whole-record false-alert budget**, the gap can be exact and large. In the finite, full-support background model below, the best externally centered test has power **90%**, the best blind correct-time detector has power **0.9%**, and even the best offline binary presence-only test has power only **4.06%**. None of these numbers comes from a new recording.

This targets the discovery and false-alarm distinction in [EM-FloatFormer Q1](https://github.com/20171806011/EM-FloatFormer/blob/26174d029899674a6e0844bcbc3f8ab0b060073e/docs/OPEN_QUESTIONS.md). It is an idealized short-event model, not a reconstruction of any existing optical-centered or BRAMS run. It also does not use timestamp leakage: the underlying null windows are exchangeable.

## 1. Observation, unknowns, and latency

There are N disjoint acquisition windows of duration T. A fixed complex matched projection is taken in each, with a two-level quantized envelope H=0 or 1 and a QPSK quadrant. The two nonzero magnitude symbols may be chosen as 1−η and 1+η for any fixed 0<η<1. Under the no-event law, each window independently has high envelope probability p, and all phases are independent uniform quadrants. Under an event at index i, only that window changes: its high envelope probability is q>p and its signal quadrant is unknown, one of the same four values. Its quadrant is fixed to that unknown value in the finite model; averaging over unknown quadrants gives the same identical phase distribution as under the null. The other windows keep the null distribution. This is an exact quantized-envelope statistical model, not a derivation from measured interference or Gaussian SNR. In fact, the detector knows the projection and the two envelope laws, so the counterexample needs only unknown time and phase; extra unknown motifs are not needed.

There is at most one event and its duration is one window. A correct localization must emit the true window index, or announce it by the end of the correct window for the causal protocol. The latter imposes **no additional delay after that window** (up to T from within-window onset). For retrospective rules we allow observations of the whole record, which can delay a decision by up to (N−1)T after the event window. The performance criterion is the minimum over event windows and allowed phases.

The common false-alert budget is α **per entire N-window record under the no-event law**. With one final alarm, it is the probability of any false alert. For a multi-alert protocol the same localization upper bound holds if α instead bounds the **expected number of false alerts per record**; bounding only the probability of any alert does not constrain how many labels a burst may falsely emit. With N=100 and T=100 ms, α=.01 corresponds to an expected upper rate of 3.6 false alerts per hour of contiguous nonoverlapping empty records. It is not .01 per window and not a rate computed only on preselected positive snippets.

An externally centered protocol is always given one candidate index. When an event exists it is the correct index; otherwise the external candidate is independent of the tested waveform. Merely receiving an index therefore does not tell the detector whether any event occurred. This accounting allows an optical helper to narrow the search, without silently changing the null budget.

## 2. Exact localization gap, including a causal achiever

Average over the four phases at any fixed candidate index i for the converse. The likelihood ratio relative to the no-event full record is then

    L_i = q/p when H_i=1;  (1−q)/(1−p) when H_i=0.

The other observations give no further information about this fixed candidate. For any detector let A_i be the event that it alerts at i (or ultimately returns index i). Its phase-average correct-i power is at most (q/p) P_0(A_i), by the likelihood bound. Summing P_0(A_i) over all candidate indices gives at most α under the declared budget: exactly the per-record false-alert probability for a single-alert protocol, and the expected count if multiple alerts are scored that way. Therefore worst-case localized success obeys

    success ≤ (q/p) α/N.

Averaging phases is legitimate for a worst-phase upper bound. The bound also applies to a detector that can wait until the end of the record or use any model of the whole observed pattern. It is not a union-bound assertion about one chosen detector.

An equality-achieving **online** rule exists whenever

    α ≤ Np / (1+(N−1)p).

At slot i=1,…,N, if no alert has occurred and this envelope is high, raise the one alert with independent probability

    a_i = α / [Np (1−(i−1)α/N)].

No alert on low. The condition ensures these probabilities are valid. By induction null survival before i is 1−(i−1)α/N and the null alert mass at each slot is exactly α/N. Under an event at i, all prior windows are still null, and the winning high envelope has probability q. Thus every event window and phase have success qα/(Np). The rule does not need future samples. Giving a fully blind retrospective scan extra latency cannot beat it at this parameter point. If the success metric accepts an index within h slots of the true one, the same budget argument gives upper bound (2h+1)(q/p)α/N, capped at one, because a reported index can credit at most 2h+1 candidates; the exact result above uses h=0.

For the centered test set α=p, inspect only the supplied candidate and alert when its envelope is high. It has exact power q and meets the whole-record false budget α; the same one-window likelihood ratio proves optimality. The blind causal-feasibility condition holds at α=p for all N. Thus the exact centered-to-blind localized ratio is N, not a change of model or threshold quality:

    N=100,  p=α=0.01,  q=0.90: centered 0.90; blind 0.009.

## 3. Even presence alone remains hard at this point

Do not mistake a localization lower bound for a presence-only one. If no location is required and the detector may wait for all N samples, the optimum at the same α is also computable exactly here. Under a uniform prior on event index and phase, the mixture likelihood ratio is the average of the L_i, hence strictly increases with the total high-count K. The exact Neyman–Pearson test thresholds K, with a randomized tie as needed. Because the resulting detection probability is unchanged by the event index or actual phase, its average optimum is also minimax. Under the null K~Bin(N,p); under any event K is an independent Bernoulli(q) plus Bin(N−1,p).

For the 100-slot example the optimum selects K>4, and selects K=4 with probability approximately 0.439553188851 to spend the rest of the budget. The exact binomial calculation yields **0.040607982358** presence-only power (between 4% and 5%). This retrospective test permits the entire remaining record as decision time and does not return the event window. The worst-window online timing result is separate.

## 4. When the gap can close, and what to change in a protocol

If the same local detector can produce a much rarer null marker, with p≤α/N at the same event high probability q, simply alert at the first high window. Null false-alert probability is at most Np; worst correct localization is q(1−p)^(N−1)≥q(1−α). In the example p=1/10,000 (same q, N, α) gives about 89.11% blind exact localization at the window deadline. This condition can come from a more informative measurement, not from retroactively cropping positives; a genuinely independent timing cue can also reduce the candidate set, and must be counted as a different observation arm.

A suitable discovery benchmark should predeclare the continuous null time, candidate windows, time tolerance and latest acceptable output. Thresholds should be set on disjoint no-event intervals, not retuned after revealing positive timing labels. Score centered/externally registered candidates and blind discovery in separate arms under a common physical false-alert denominator. Report at least **(i)** alarm anywhere, **(ii)** correct location at the permitted tolerance, and **(iii)** decision delay. Include a rare-marker regime as a positive control where blind scanning should not lose much. A high centered sensitivity without such a blind test proves neither ability nor inability to find the event before labels.

## 5. Exact verification

    python3 -B verify.py | cmp - exact-check.txt
    lean --trust=0 -DwarningAsError=true BlindEnvelope.lean | cmp - lean-axioms.txt

Lean 4.19 checked eight declarations: general likelihood-weight/alert-sum bound, maximum-to-minimum averaging, envelope ratio, monotone mixture count, the global count cutoff and strict power interval, valid causal hazard and rational gap arithmetic. The operational minimax and continuous-time interpretation are written, not end-to-end Lean theorems. The independent standard-library Fraction checker verifies the 100-slot exact schedule and presence statistic, checks 30 small pattern-level LP instances against the scheduled rule without assuming its form, and evaluates the rare-marker positive control. No new models, RF acquisitions, or paid computation were used.
