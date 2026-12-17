# Prospective scoring and calibration checklist

This is a **preflight option** to pin before data collection. It does not replace
the [published design](https://github.com/20171806011/EM-FloatFormer/blob/83e20cbf7efd1f1ae64e90532674d671cd24decc/research/lv5-reverse-frontier-dec14/01-continuous-frontier/PREREG.md).
No observations from a real instrument have been inspected. None of the
numerical results below is a statement about access to a particular lab.

## Freeze before collecting any held-out rows

1. A unit is a newly randomized **independent physical run** with fresh held
   position, fresh noise tape and immutable ID, containing three arms (F,W,S).
   Keep the physical target fixed across all arms. Use 16,384 such units,
   not 49,152 independent trials. Shared sealed dither at each stage across
   arms is allowed; use independent draws across stages and units. Never let
   a controller see the dither, arm-order randomization seed, offline raw
   comparator bits, or reference meter. If runs share an uncontrolled batch,
   repeated position or unresolved drift, report clusters and the failure;
   do not promote correlated cycles to independent units or switch analysis
   targets after unsealing. The primary binomial calculation assumes iid
   paired runs sampled from the same mixture, not an arbitrary stratified quota.
2. Before truth is unsealed, save the commanded thresholds, actual device
   settings, hold margin, transition/timestamp convention, raw comparator
   trace, sealed dither commitment, issued receipts, old bit and immutable
   model density per terminal label. Authenticate timestamps and one-to-one
   joins. Repeat no reads. The independent meter must bound the latent over
   the full hold. Require an unambiguous old bin; a possible wrong bin puts
   zero density on a possible truth and destroys a bounded unconditioned score.
   Block the entire affected primary acceptance instead of removing or clipping
   a row. This must be guaranteed by design or marked unresolved; never
   silently truncate the prior at boundaries.
3. Use the frozen 1,024 distinct calibration positions per physical bin and
   configuration, separate from held-out runs. Record the independent truth
   discordance (limit 0.005) **separately** from voltage uncertainty, dither
   errors, branch crossover deviations (limit 0.01) and between-arm contrasts.
   Record actual denominators. For each arm, stage and prefix, report errors
   and counts by issued threshold, in/out predicate, outer versus inner
   strip, old bin, arm order and acquisition block. Include uncertain
   classifications as intervals; do not impute the most convenient side.
   Check analog and dither separately, especially independence of the dither
   from raw error, command, truth and previous responses. The example defect
   in [README](README.md) is visible in the command × strip breakdown.
   No post-calibration retuning of the held-out course.
4. The numeric tolerance is not itself a confidence statement. Even granting
   1,024 independent trials **in a single branch**, for each nominal rate
   a two-sided exact 95% binomial interval can never fit within ±0.01.
   For \(k_0=\lfloor1024p\rfloor\), the lower tail at \(p+0.01,k_0\)
   and the upper tail at \(p-0.01,k_0+1\) both exceed 0.025. Monotonicity
   rules out every success count. This is an integer calculation, not a
   normal approximation. Point screens can still pass. If statistical
   assurance of the calibration box is required, those data alone are
   insufficient. Do not add positions or weaken a gate after seeing results.

## Held-out tests

* Use the same command table and fixed model in [bench.txt](bench.txt),
  not a learned recalibration. Validate all labels and hashes; W retains
  the **true** first receipt and inverts only the second command. Check
  that W step three uses its own executed step-two likelihood. F, W and
  repeated-half S have the same read count. Compare the complete nominal
  posterior against the actual reported density on every joint cell; report
  the first deviation, maximum pointwise log-density deviation where finite,
  normalization and per-arm realized gain minus nominal expectation. S is
  diagnostic. A stale decoder, hidden measurement or missing paired unit blocks
  the model comparison, independent of scores.
* For F+, F−, W+, W− (sign of first response), use exact two-sided
  Clopper–Pearson intervals at individual confidence 99.5%, tail 1/400 each
  side. Bonferroni gives at least 98% simultaneous confidence among these
  four branch probabilities under the stated sampling assumption. Require
  **containment**, not overlap, in [0.47,0.53] twice, [0.67,0.75] and
  [0.25,0.33]. Each conditional denominator is the corresponding first
  response count, not 16,384. Empty branches cannot pass. All four
  intervals and counts must be published, including failures.
* For the paired primary score apply the one-sided 95% empirical-Bernstein
  inequality of [Maurer and Pontil, Theorem 4](https://arxiv.org/pdf/0907.3740)
  to the sign-reversed, affinely normalized contrast. If its true row scores
  were known the lower limit would be
  \(\bar D-\sqrt{2V\ln(40)/n}-7W\ln(40)/(3(n-1))\),
  with unbiased sample variance \(V\) and **a priori** range width
  \(W=C+2(L+M+N)\). Require **strictly greater than 0.08 bit**. Confidence
  for this endpoint is separate from the branch family, not a joint 98%
  coverage claim. [NIST's binomial construction](https://www.itl.nist.gov/div898/handbook/prc/section2/prc241.htm)
  gives the tail inversion used for the branch intervals.
* [meter.py](meter.py) accepts prejoined synthetic-style histogram keys
  (three F booleans, three W booleans, rational lo and hi in a known old
  bin), with integral multiplicities. This **is not an ingestion system**:
  provenance and independent run validation happen before aggregation.
  For each row compute the minimum and maximum \(l_i,h_i\) of the log
  density ratio on the same closed reference interval for both arms. Only
  the left endpoint and commanded thresholds in that interval need testing.
  For every possible true score vector, \(\bar D\ge\bar l\) and

\[
 V\le\frac{1}{n-1}\min_{c\in\{\bar l,B+C/2\}}
 \sum_i\max\{(l_i-c)^2,(h_i-c)^2\}.
\]

  This follows since empirical centering minimizes the sum of squares.
  Both upper bounds hold simultaneously; no model selection is involved.
  Use these conservative replacements even when the errors within their
  hard bounds are correlated. This is a bound on the *true* score EB limit,
  not EB on artificially favorable meter values. If the instrument provides
  only probabilistic intervals instead of hard coverage, these assurances
  do not apply without separate simultaneous error accounting.
* **Controls:** two-voltage, one-bit cache, one BSC(1/4) read, n=4,096
  independently paired runs. For the rectangular and XOR arms let
  \(\rho_r,\rho_x\) be each nominal read likelihood at the true emitted bit.
  Jointly evaluating both query scores gives
  \(\log_2(\rho_r/\rho_x^2)\), mean \(h_2(1/4)\), range width
  \(3\log_2 3\). Use the paired lower limit above with this width and
  threshold 0.5 bit. At p=0 both gains agree exactly under perfect responses;
  this is a diagnostic only. Impossible receipts or wrong bins invalidate
  a noiseless check; never clip them. Report calibration failure, model or
  control disagreement, and inconclusive uncertainty separately. A mean
  above threshold with a lower bound below it is **not** a pass.

## Exact prospective assurance, not data

Assume exact nominal channels, uniform within-bin prior, same fresh dither
flips for both arms at each stage, iid independent positions across runs,
correct old bins and complete logs. Condition on the physical prerequisites,
not on selected scoring outcomes. Then the two arms share the first response,
and all three error contrasts vanish: \(D=B+CZ\), \(Z\sim\mathrm{Bernoulli}(194/273)\).
Their within-run dependence is deliberate. With independent dither instead,
the nominal mean is unchanged but the exact variance increases from
0.345463410 to 2.536250495 bit²; the assurance below no longer applies.

[assurance.py](assurance.py) gives a union **lower bound on the chance of
passing** the four interval-containment tests and the primary EB threshold.
It is not an observed confidence level and excludes calibration, XOR,
instrument or acquisition failures. The argument is:

1. The shared first-positive count is Binomial(16,384, 1/2). Outside
   7,808…8,576 charge complete failure. For each of the 769 possible
   in-band sizes, find the smallest success count whose upper tail at
   the lower gate edge is ≤1/400. Reflect failures for upper edges.
   For a given size compute the probability of missing this cutoff at
   the true nominal parameter. Take each tail's worst size.
   Four F tails and two each of the W tails suffice; no inter-arm
   independence is assumed. All pass comparisons and risk bounds use
   integer binomial sums. The implementation updates the cumulative
   numerator by adding a single Bernoulli draw and checks the two
   inequalities defining minimality after each update. Floats only seed
   a candidate and display noncritical endpoints.
2. At exact truth, at least 11,305 W agreements suffice: the empirical
   variance with denominator n is at most \(C^2/4\). Charge the binomial
   risk of fewer agreements. The joint lower bound is **0.973568337256862**.
3. Now allow an arbitrary hard reference interval covering each true
   position and contained within \(w=0.0003\) of that position in local
   coordinates. A symmetric interval of radius 0.00015 around a reading
   with that guaranteed error suffices, provided the old bin is certain.
   This is a **design example**, not a claimed instrument resolution.
   First-step contributions cancel even if the interval crosses 1/2.
   There are ten other distinct thresholds; the minimum spacing of the full
   grid is 621/48608, greater than twice w. With a shared first reply the
   second thresholds are different, all third thresholds are disjoint,
   and at most one term can change, by at most \(M=\log_2(31/8)\).
   A run with truth within w of any of the ten thresholds is charged as an
   edge row even if the threshold was not actually used. Its probability
   is \(20w=0.006\). The edge count is binomial; it need not be independent
   of the W agreement count.
4. At least 11,450 agreements and at most 130 edges suffice: with
   \(e=130/16384\), lower the mean to
   \(B+C(11450/16384)-Me\) and upper bound the empirical variance with
   denominator n by \(C^2/4+(CM+M^2)e\) using the fixed center.
   The robust EB lower bound is then at least 0.08074618 bit.
   Charge the two exact binomial failure tails and the branch failures
   by a union bound. The resulting lower bound on joint passage is
   **0.972202237374366**. The code includes small outward rounding
   allowances. This calculation is conditional on the ideal analog model;
   it does not certify power against an arbitrary calibrated alternative.

## Sensitivity and diagnostics

[bench.txt](bench.txt) stress-tests exact continuous populations by splitting
the prior at every threshold and its ±reach translates. Printed lower-field
means minimize F-minus-W jointly over a truth-centered neighborhood, a
pessimistic envelope for unknown meter intervals with that reach. At nominal
noise, reach 0.005 yields a lower-field mean of 0.0769144 bit; in the
pointwise worst channel, reach 0.001 gives 0.0794214. These are **not**
claims that smaller actual intervals will fail. They show why voltage
uncertainty and the rate of outright discordant truth labels must not be
conflated.

Integer fixtures are deterministic largest-remainder tables, not independent
runs. At the sharp pointwise corner, this fixture gives a 0.090732-bit mean
but only 0.070813 as a lower statistic; at the branch-average defect all
four interval windows contain their respective confidence intervals but
the mean is only 0.077539. These test the implementation, not the world.
Logs use an atanh series on [1,2] and a positive geometric tail; means and
variances use rational intervals. EB square-root upper bounds use integer
square roots. A failed gate must remain a failure or an inconclusive result
as appropriate, not a reason to change sample counts or thresholds.
