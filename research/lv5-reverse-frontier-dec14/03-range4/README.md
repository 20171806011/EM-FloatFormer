# RANGE-4: one feedback opportunity can have a non-monotone timing value

**Scope.** This package is an exact, synthetic, finite benchmark for selecting a
policy _and_ an online controller from the world, task and budgets. It is not a
universal principle, a continuous theorem, a scalability claim, a field test,
or an independent test of another theorem. No real data or private inputs are
used. A lock inside the working directory is not external preregistration.

The most informative case is three observations. Give an agent one opportunity
to choose the next measurement using its current state. Does it matter if it
can do so on read 2 or on read 3? Allow two first-stage labels and four final
labels. With two labels after read 2, **no**. With
three, **yes, strictly**. With four, **no again**. This holds over the entire
strict-noise interval, not just at a fitted parameter. The labels are accessible
states: three and four labels both fit in two unconstrained binary storage bits.
Do not turn this result into a non-monotone claim about ordinary bit budgets.

## Experiment and reference

Draw one latent ordinal X uniformly from {0,1,2,3} and retain it throughout.
On each read pick a threshold a in {1,2,3}. Receive the bit [X ≥ a] flipped
independently with probability p. Repetition is legal. At each step, given X and the past,
the new noise bit is independent and the cut determines the next receipt law.
Do not condition on the entire future action trace of an adaptive policy.
The observations need not be marginally independent. In particular, if both thresholds equal
2 the covariance of the two returned bits is (1−2p)²/4.

After the last write, choose which bit of X to report (MSB or LSB), uniformly
and independently. The primary risk is the probability of error on this one
question. Encoding both possible answers as a digit d, the joint expected loss
uses Hamming(X,d)/2; it is **not** the probability of a wrong digit.

* **Timing.** Horizon R=1,2,3, exactly R reads. At public slot t the controller
  picks its threshold from the current label (active) or a constant independent
  of the label (open-loop, called fixed below). State is replaced by a function
  of the current label and the new receipt. It starts at a singleton. There is
  no side tape, free previous-action copy, stopping decision or query-dependent
  final write. A known deterministic action is already implied by the label.
* **Budgets.** At the t-th intermediate write M_t can be any integer 1..2^t;
  terminal L is 1..4. Extra intermediate labels cannot split a single
  deterministic receipt history. Four terminal labels suffice for all possible
  pairs of responses. Width is a cap: unused labels are permitted.
* **Comparator.** At each R use the *same full-history active* benchmark with
  the same prior, threshold library, noise, read count and query timing for all
  profiles; the fixed full-history value is given separately. No free latent X.
  Meeting the locked tolerance means excess ≤1/64, not exact attainment.
* **Randomness.** The result is an exact Bayes optimum under a specified law,
  not minimax. Randomized finite mixtures of legal deterministic policies
  cannot improve this scalar average. More generally, controller randomness
  independent of X, noise and the question can be drawn in advance, fixing
  a table at each public time. The induced distribution is over finitely
  many deterministic machines, even for a continuous exogenous seed.
  This does not license a history-dependent action log, random advice
  correlated with X, or a source of uncharged storage.

**Protocol order.** [PREREG.md](PREREG.md) fixes the 1/8 case, all widths,
comparator, tolerance, two solvers and negative controls. [EXTENSION.md](EXTENSION.md)
freezes the exploratory all-p question **after** the nominal forward calculation.
The feedback-timing comparison and closed forms were subsequent discoveries, not
preregistered confirmatory outcomes. SHA-256 sidecars bind the texts, but do not
by themselves prove a wall-clock time. None of these arithmetic exercises is a
new physical observation.

## Locked rational point p=1/8

A cell with two entries is fixed ; active. K denotes the number of labels
immediately before the last read. Every unlisted reference to L concerns the
number of **terminal** labels. These rows include all 88 cells by collapse.

| Reads and intermediate capacities | L=1 | L=2 | L=3 | L=4 |
|---|---:|---:|---:|---:|
| 0 (no evidence) | 1/2 | 1/2 | 1/2 | 1/2 |
| 1, or any final predecessor K=1 | 1/2 | 5/16 | 5/16 | 5/16 |
| 2 with K=2; or 3 with M1=1 and K≥2 | 1/2 | 5/16 | 59/256 | 7/32 ; 19/128 |
| 3 with M1=2,K=2 | 1/2 | 299/1024 | 215/1024 | 97/512 ; 19/128 |
| 3 with M1=2,K=3 or 4 | 1/2 | 139/512 | 409/2048 | 19/128 ; 131/1024 |

The full-history (fixed, active) values are (5/16, 5/16) at R=1,
(7/32, 19/128) at R=2, and (19/128, 131/1024) at R=3. At R=1 either mode with L≥2
passes. At R=2 only active (2,4) passes. At R=3 the allowed risk is
147/1024 = 588/4096. **Exactly** active (2,3,4) and (2,4,4) pass; neither a
second label in place of the third intermediate label nor any fixed plan works.
These acceptance statements concern the locked two-mode experiment.
An early-only controller on (2,3,4) from the exploratory extension *also*
passes the tolerance although it does not attain exact optimality.

[grid.json](evidence/grid.json) contains a checked forward witness for each
nominal cell. Each (actions, writes) lists one threshold per incoming state and
a flattened two-outcome update table indexed by 2·state+receipt, all state IDs
zero-based. The final decoder lists one digit per label. The integer numerator
is divided by 8^(R+1). [reverse.json](evidence/reverse.json) supplies all
minimal polynomial vectors and separately realizing rules. [controls.txt](evidence/controls.txt)
reports independent full-history recursion, prefix counts and negative controls.

## Exploratory closed forms

Write d=1−2p, A=p(1−p)d/8, D=d²/8 and take 0≤p≤1/2. Let

```
E₂ = p + p d/4,      E₃ = p + p² d/4.
```

For R=2 with M1=2,L=4, active risk is E₂ and fixed risk E₂+D.
For R=3, M1=1,K≥2 is just that two-read experiment (also for other L).
A final predecessor with K=1 discards the whole prefix, so only the last
threshold matters. At R=1 there is no feedback.

For R=3, M1=2,L=4:

| K | Active minimum | Fixed minus active |
|---|---:|---:|
| 1 | (1+2p)/4 | 0 |
| 2 | E₂ | min(4A,(1−p)D) |
| 3 or 4 | E₃ | min(2A,D) |

Thus the third intermediate state is worth exactly 2A at full terminal
capacity. The fourth costs nothing to omit. For 0<p<1/2 across the whole grid,
feedback gives a **strict** improvement iff R≥2, K≥2 and L=4. In particular,
at K=3 the terminal losses (L=4,3,2) in active mode increase by exactly
d(1−p)²/8 per lost label, *and* the first lost terminal label erases the entire
active-vs-fixed advantage. A fixed policy’s loss need not behave this way;
this compares the best policies in each class.

### One opportunity to react

Keep M1=2,L=4. “Early” means the second threshold may depend on the first
receipt, but the last threshold is the *same for all states*. “Late” means
the second is fixed, and the last threshold can depend on the second label.
The feedback slot is designated in advance; actions and updates still obey the
same finite-state rules. This is neither a variable stopping problem nor
permission to retain a second action choice for free.

| K | Early minimum | Late minimum | Early penalty at p=1/8 |
|---|---:|---:|---:|
| 2 | E₂ | E₂ | 0 |
| 3 | E₃ + min(A,D) | E₃ | 21/2048 |
| 4 | E₃ | E₃ | 0 |

At K=3 and p=1/8 the four normalized numerators (over 2048) are **304 fixed,
283 early, 262 late, 262 unrestricted**. For every strictly noisy informative
channel, moving the same feedback slot to the last read helps exactly in
the middle case. When p≥(3−√5)/2, early-only at K=3 is as costly as **no**
feedback; late feedback still helps for p<1/2.

A single explicit late controller is optimal for K=3 or 4 at every p:

1. Measure the middle threshold 2 twice; retain the count of positive
   receipts (one bit after read 1, three possible counts after read 2).
2. For counts 0,1,2 use respective last thresholds 1,3,3.
   For a negative/positive last receipt write digit (0,1), (0,3), (2,3),
   respectively. The final query selects the requested bit of that digit.

The two discordant histories 01 and 10 have exactly the same likelihood
p(1−p) for each possible X. The design deliberately creates two histories
that can be merged without losing any posterior information at that cut.
Simply examining the state count of an *already chosen* feedback policy
would not show that an equally good policy could be designed this way.
An early optimum at K=4 instead uses cuts 2, then 1 or 3, then constant 2.

### Uniform tolerance without knowing the noise

There is a stronger resource statement that is easy to miss if one studies
only exact optima. With one fixed machine chosen **before knowing p**, require
loss at most the *noise-aware* full active optimum plus 1/64 for **every**
p in [0,1/2]. For the three-read two-mode experiment the necessary and
sufficient profiles are still exactly active (2,3,4) and (2,4,4). Necessity
already follows from the nominal p=1/8 lower bound. For sufficiency even a
single *early-only* machine works at both profiles:

1. Probe 2, then probe 1 if the first receipt is 0 and 3 otherwise.
2. Write state I for 00, state II for 01 **or** 11, state III for 10.
3. Probe 2 regardless of that state. On receipt 0/1 output the pair of
   alternative digits (0,0), (1,3) or (0,2) for I,II,III respectively;
   the selected digit is written before the query.

Its risk is E₃+A at every noise level, which is strictly above the full
optimum in the interior. Yet A=d(1−d²)/32 ≤1/64 because
2d(1−d²) ≤ d²+(1−d²)² ≤ 1 on [0,1]. Thus the same experimental tolerance
that separates active from fixed at 1/8 cannot distinguish an exact-optimal
late controller from this suboptimal early controller, even under a uniform
unknown-noise requirement. This is an exploratory inference; no physical
calibration or new measurement is asserted.

### Ties and boundaries

The two fixed polynomials cross at p=1/6 for K=2 and p=1−1/√2 for K≥3.
The two early-only polynomials at K=3 cross at p=(3−√5)/2. In each case the
first listed branch of the minimum is best below the interior crossing,
the second above; both attain at equality. The factorizations are checked in
`RF4.crossings`; solving the three elementary equations for their roots is
written. At p=1/2 all risks are 1/2. At p=0, three reads with M1=2,K≥2,L=4
can achieve zero error even without feedback. In contrast the two-read
case with M1=2,L=4 (also its padded counterpart) keeps a feedback advantage
of 1/8 even at p=0. All statements concern risks or exhibited optimizers,
not uniqueness of tables.

## Why this is a global optimum, not just a winning policy

**Canonical form.** For three reads write a tree as a first threshold, two
possible second thresholds, and four residual rules indexed by the pair of
early receipts. A rule consists of a final threshold and two predicted digits.
A singleton after read 1 forces equal second thresholds and equal rows of
the table of rules. At most K distinct rules can occur after read 2, and
at most L different output digits can occur across the *whole* tree. For
fixed schedules the second thresholds agree and all final thresholds agree.
Conversely, write a state representing each distinct rule, then a terminal
label for each digit in a common decoder. The normal form and actual
finite-label machines are equivalent in **both** directions, including the
last-threshold and second-threshold restrictions. No optimality of an
initial policy is assumed.

**Proof by nonnegative coefficients.** For a given policy let n_k be the sum
of the two mismatch indicators over X and the flip strings with exactly k
flips, counting multiplicities. Causal readout does not change the
probability of each flip string. Define

```
E(p) = (1/8) Σ_k n_k p^k (1-p)^(R-k)
     = (1/8) Σ_j w_j p^j (1-2p)^(R-j),
w_j  = Σ_{k≤j} binomial(R-k,j-k) n_k.
```

The second basis is nonnegative on [0,1/2]. At R=3, for instance,
the weight per mismatch along a path with zero, one, two or three errors
is respectively (1,3,3,1), (0,1,2,1), (0,0,1,1) or (0,0,0,1).
This counts the expected loss over all histories, *not* a worst-history
criterion. For a fixed final decoder set and fixed cut, sum these charges
over the histories required to share a rule. Then minimize over each
allowed prediction separately for each of the two final receipts. If
the last threshold is active, minimize over its three choices. These are
componentwise lower bounds: the minimizing actions can differ between
coordinates. They only imply an exact optimum when paired with a common
realizing controller.

For K=2 every legal partition of four histories is covered by four singleton
splits or three pair splits. A one-block assignment can be duplicated into any
of them. For K≥3 in the main experiment an unrestricted four-way lower bound
already has a three-state witness. For the timing variant K=3, at least one
of the six pairs shares a residual rule. Each of those six lower bounds
has to be included. Every split uses one common terminal decoder and, when
required, one global last cut.

**Why comparing each minimum coordinate alone would be wrong.** With M1=2,
L=4, the fixed optimum can switch. The following are the two realizing
vectors per regime; choose the lower evaluated risk.

| Regime | First | Second |
|---|---|---|
| Fixed K=2 | (0,14,40,32) | (1,11,36,32) |
| Fixed K=3,4 | (0,10,36,32) | (1,10,34,32) |
| Early only K=3 | (0,9,35,32) | (1,10,34,32) |

At K=2 fixed, the coordinatewise fiction (0,11,36,32) has no common witness.
To recover the disjunction, also bound 64w₀+w₁ and 64w₀+w₂. If w₀=0
the first vector is a lower bound; if w₀≥1 the second is. For early-only
K=3 use 64w₂+w₀ and 64w₂+w₁ instead: if w₂=34 the second vector is a
lower bound and otherwise w₂≥35 yields the first. These extra integer
tests are inequalities, not a floating-point scalarization or an assumed
sufficient statistic. The same logic certifies every p in the interval.

**Independent routes and adversarial controls.**

1. [forward.py](forward.py) iterates every *literal* prefix table and propagates
   integer state-by-X masses. It optimizes the last read by enumerating each
   terminal decoder set and minimizing the two posteriors per state. Enlarging
   a decoder set with unused digits has no cost. The final cut is either shared
   across all states or optimized per state, as appropriate.
2. [reverse.py](reverse.py) instead enumerates partitions of receipt histories;
   it computes Hamming mismatches by latent value and flip string, takes
   integer direct minima, and forms an exact Pareto set of coefficient vectors
   by adding residual-rule options. Deleting dominated partial vectors is
   sound after fixing the common decoder, cuts and partition, since the
   rest of the choices are independent and costs add. Each surviving
   vector has a replayable tree. The compact rule field is
   [prefix,retain-first,block masks,last rules]. Bit j of a block mask
   denotes predecessor history j; j=2·first+second for retained first
   receipts, j=second otherwise at R=3. For R=2 use j=first, for R=1 use
   zero. A last rule is [cut,negative digit,positive digit]. The solver
   neither imports nor calls the forward optimizer. It reads forward
   output only for cross-checks.
3. [audit.py](audit.py) also computes the full-history references by direct
   decision-tree recursion and checks every nominal tolerance flag. With
   p=1/2 all 88 cells recover 1/2. Two intentionally wrong interfaces both
   reduce a legal loss of 5/16 to 19/128: secretly retaining the chosen
   second action through a singleton cut in (2,1,4), or revealing the
   question before the final write in (2,2). Four corrupted controller
   records must be rejected. These are synthetic controls, not empirical
   accuracy measurements.
4. The finite kernel checker uses neither Python optimizer for its lower
   bounds. [witness.py](witness.py) only supplies candidate trees; membership,
   legality and achieved scores are proved again inside the kernel. The
   timing witnesses are written out in [Timing.lean](src/Timing.lean).

## What is machine checked?

The theorem names below live in namespace `RF4`.

* [Oracle](src/Oracle.lean), [Cert](src/Cert.lean), [Order](src/Order.lean),
  [Lower](src/Lower.lean) and [Envelope](src/Envelope.lean) give the finite
  reduction, kernel-evaluated tests for every terminal codebook, and
  `envelopeLower`. The tests use `decide +kernel`, not native evaluation.
  [Witness](src/Witness.lean) checks every required vector is attained.
* [Labels](src/Labels.lean), [Machine](src/Machine.lean): `machineIff`
  and `fromTreeStrong` establish the exact normal form and implementable
  fixed-action restrictions. [Risk](src/Risk.lean) gives `evScore`, the
  path-product interpretation, `discardFirst`, `discardFirstTwo` and
  `exactResource`. [Joint](src/Joint.lean) proves `machineResource`:
  for any real 0≤p≤1/2, any permitted widths, feedback mode and target,
  some legal machine reaches that target iff the displayed lower envelope
  is low enough. `finiteRandomization` proves the finite-mixture inequality.
* [Timing](src/Timing.lean), [Gaps](src/Gaps.lean), [Joint](src/Joint.lean):
  `gainPositive`, `earlyEither`, `firstOnlyGap`, `timingWindow` and
  `nominalTiming`. [Consequences](src/Consequences.lean) checks
  `instantMiddle`, `lossCurve`, `terminalStep` and `nominalPass` (all
  three-read profiles against the active reference at 1/8). It also proves
  `earlySameMachine` and `noiseBlindPass`, with a *single* table before the
  universal noise quantifier.
* The executable mathematical definition is the three-read machine and
  explicit sum over X, binary paths and the two mismatches, normalized by 8.
  Shorter experiments embed by dummy prefix reads. The interpretation of the
  normalized sum as the stated generative experiment, the seed-to-table
  argument for arbitrary exogenous randomization, the dummy embedding as a
  shorter **physical** experiment, the converse coding in ordinary bits,
  and general binomial identity are written explanations. The kernel itself
  proves the concrete three-slot polynomial identity, dummy loss equalities
  and finite-mixture inequality. Python output, nominal controls and the
  whole JSON ledger are reproduced on CPU, not asserted to be Lean objects.
  No discovery priority or robustness to different priors, comparator drift,
  dependent noise, continuous targets, longer horizons or other losses is
  claimed.

## Offline replay

The CPU path requires standard-library Python 3.10+ only. For Lean, use the
Linux x86-64 binary versions and prebuilt Mathlib checkout in
[toolchain-lock.json](toolchain-lock.json). No network access or installers are
used by the verification scripts. Given those dependencies:

```sh
sha256sum -c SHA256SUMS
python3 -B verify.py --cpu
export PATH="/path/to/lean-4.36.0-linux/bin:$PATH"
export MATHLIB_ROOT=/path/to/mathlib4
python3 -B verify.py
```

The full run repeats CPU checks, recompiles into an empty temporary directory,
records source hashes and actual commands, checks each module with
`leanchecker -v`, runs `#print axioms` on each named theorem and replays the
combined import from a fresh environment via `leanchecker --fresh -v Replay`.
It compares the transcript byte-for-byte with [kernel.txt](evidence/kernel.txt).
Use `python3 -B verify.py --print` to print a new run to stdout without
overwriting the archived transcript. No custom axioms or holes are allowed.

