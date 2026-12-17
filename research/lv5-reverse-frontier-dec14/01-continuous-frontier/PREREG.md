# Locked prospective gate: same physical state, feedback vs wrong receipt

Status: **DESIGN ONLY**. Frozen before any scoring or acquisition; no hardware,
cloud resource, test trace, or data ordered or accessed. English technical gate;
equal clock, transparent read actions, independent truth. The theorem below
is distinct from this falsifiable physical transfer proposal.

## Primary calibration target

1. Use a non-weapon bench sensor, e.g. a tunable scalar voltage held constant
   through three comparator reads, with a separately calibrated reference
   voltmeter or pre-recorded instrument truth inaccessible to both read
   controllers. Normalize the voltage to [0,1]. Program exchangeable random
   positions approximately uniform within each of two coarse half-range bins;
   log independent truth and its uncertainty at every episode. Old read tells
   the half-range only (one cached bit). Remap each old bin to [0,1] for
   issuing read commands. The full-history reference receives the same coarse
   old reading and the true received comparator bits, not the reference meter.
2. All arms use exactly three binary replies with planned independent BSC
   crossover probabilities (2/9, 8/39, 2/7). Implement deliberate dither with
   independently drawn sealed bits (or first establish equivalent sensor noise
   from an independent calibration cohort). Plans include calibration away
   from endpoints, separately checking analog comparator and dither. As real
   sensor residuals may depend on command and truth, report first where the
   ideal channel hypothesis fails. No hidden electronic state or diagnostic
   leakage, no retries, freezes and caches fork from the same old record.
3. Feedback arm reads [0,1/2] first. At step 2 it chooses the lower-limit
   interval [0,9/28] on a positive first reply and [0,19/28] on a negative
   reply. Wrong-receipt control uses the other first-reply command, keeping the
   true first reply in its decoder. Both arms use the true posterior from
   actually executed commands for step 3 and output a complete calibrated
   density, no clipping or renormalization by selected success. A third static
   control repeats the first interval and is scored, diagnostic only.
4. Fixed course: 16,384 paired new independent episodes (three arms on the same
   physical positions, arm order randomized), 1,024 separate calibration
   positions per physical bin for each sensor configuration; no sample-size
   escalation upon seeing score. All commands and the log-density decoder
   checked before truth is unsealed. Preregister shared cross-arm hardware
   load, sampled prior, voltage margin relative to the independent instrument,
   dither check, and immutable full row IDs. Paired fresh noise across arms
   is permitted if per-arm chronological independence holds; record the
   pairing seed offline, not in the controller. Mark acquisition failures;
   never let observed outputs choose which losses to drop. Any missing or
   unjoinable primary row or non-independent truth blocks primary acceptance.
5. Model predictions for step 2 are conditional positive-reply frequency 1/2
   for the feedback arm and 194/273 after positive reply, 79/273 after
   negative reply, for the wrong-receipt arm. Calibrate crossover to within
   0.01 per branch and independent truth discordance ≤0.005 in separate
   calibration runs before no-retune evaluation. At held-out evaluation,
   simultaneous 98% binomial confidence intervals (Bonferroni across these
   four branch proportions) should lie inside [0.47,0.53] for true feedback
   and [0.67,0.75] / [0.25,0.33] for wrong receipt. Report counts and all
   intervals including failures. The expected held-out feedback total
   log-score gain exceeds wrong-receipt gain by 1-h_2(194/273) bits, even
   though the latter uses feedback normally again at step 3. With paired
   arm differences and the instrument's bounded error envelope, the
   independent prespecified one-sided 95% empirical-Bernstein lower bound
   must exceed 0.08 bit for acceptance; calculate a bounded-score confidence
   interval using the fixed model likelihood ratios and fixed sample, no
   excluded outliers. If too wide, inconclusive rather than passed. Also
   report posterior score error relative to the fixed ideal predictions.
6. Negative gate on two independent voltages: n_1=n_2=1, old one bit. Compare
   storing the first voltage half-bin and probing the second with storing
   the XOR of halves and probing the first. One BSC(1/4) read, tasks are
   marginal log densities for either voltage, late and both evaluated.
   Match command window length, memory width, noise and timing. Expect the
   *sum* of coordinate gains to differ by h_2(1/4) bits in favor of the
   rectangular cache; a paired lower bound above 0.5 bit is a positive
   control for the information geometry, not field-proof that every
   nonlinear receiver obeys log-loss eligibility. Use same independent
   truth and loss normalization, fixed 4,096 held-out episodes; no extra
   readings to improve a failing arm. A second diagnostic uses noiseless
   bit flips (p=0) to intentionally remove the expected gap, not as an
   eligible noisy experiment.

## Limits

This measures the frozen calibration model, not a production radio or 4B
host. Action-dependent hidden truth, nonstationary response, selective
retention, channel-memory leakage, logarithmic score computed on rounded or
clipped reports, or analog regions defined only by the test truth would
invalidate the protocol. Calibration failure, positive model-test failure and
inconclusive confidence must be kept separate. The all-controller width,
sharp continuous-gain polytope and linear-vs-logarithmic many-round bounds
are mathematical, not established or falsified by a single benchmark.
Sixty output labels, rank, accuracy, or completion time in a downstream
model are not substitutes for these prespecified likelihood observables.

