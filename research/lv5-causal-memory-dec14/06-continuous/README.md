# The price of a late instrument setting

**CST-90 | Continuous common-suffix transfer, synthetic only.** A first receiver
packet can be saved in two bits if we already know which of two measurement
bridges is needed. If the same setting arrives just one read later, three
bits are necessary and sufficient. That extra bit is **not** the setting
itself: it is decided in the future. The old memory has to preserve two
different ways to exploit the same future calibration.

This extends the operational question in
[finite-read gluing](https://github.com/20171806011/EM-FloatFormer/tree/7a4d0c2e887582ec761d1db3f169c47ba837d19f/research/causal-finite-read-gluing).
That result compiles a prescribed residual tree; here we optimize over
measurable continuous-input encoders, including soft cells, at nonzero
loss. The setting is revealed after the old label is frozen but before
choosing the terminal probe. The **question**, independently, arrives only
after all reads. Do not conflate those times.

## Decision and sharp bounds

Each mode has the same two independent hidden target signs, a baseline
success of 5/8 on the routed target and a full-history success of
5/8 + 3/(64π) ≈ 0.639920776 on each possible question. No latent truth
or extra reading is given to the reference. Score the **fraction of the
incremental gain** over 5/8, not raw accuracy; also require the independent
second question at its reference level. The first-stage storage prices are:

| When the setting is known | Smallest old library at 90% gain | Sufficient old content |
|---|---:|---|
| Offset E in advance | 2 | Observed polarity |
| Coherent H in advance | 4 | Quadrant of phase after folding polarity into it |
| E or H only after freezing | **8** | Polarity and the unfolded phase quadrant |

All arms use the same two labels for the next command, four terminal labels,
two calibration receipts, and exactly one paid terminal reading. All proper
controlled projections of the receipts agree across modes, including
when the true answers are kept by the evaluator. The 1-bit E-optimal
encoding loses **all** H feedback gain even with a replacement decoder;
a different 1-bit statistic recovers 2/π in H. Thus "calibrated when
evaluated alone" is not the property needed at a handoff.

For every n ≥ 2, write f(n)=sin(π/n)/(π/n). The H-only optimum with n
old names is precisely f(n). Asking that **both** possible modes recover
at least f(n), with a single old encoding, costs **exactly 2n names**.
The delay costs one bit even after rounding log2 up to a whole bit. This
is a family of matched tolerance levels, not a claim of exact doubling
at every possible tolerance. The separate 90% decision is proved directly,
not by rounding f(4) down. H itself cannot hit its exact oracle at any
finite size. Its normalized loss is between 2/(3n²) and π²/(6n²).

## A test that could disprove transport

Freeze a common later calibration with observed polarity + and phase
between 52.5° and 67.5°. Pair old packets of polarity + whose phases are
in that range or its mirror. Compare the success probability of the plus
terminal probe to the minus probe, under known independent truth.

* E: the plus probe wins by ≥2.32 percentage points in both old packets.
* H: it wins by ≥4.52 points on the first and loses by ≥1.21 on the mirror.
* For the exact old pair ±60°, the H reference needs opposite probes on
  **2/3** of common uniformly random suffixes. E never does.

The sign test has a much larger margin than the 90% memory threshold:
H with four sectors exceeds that threshold by only about **0.00000472
absolute probability**. A small finite benchmark should not be used to
claim that the exact 90% crossover was observed. The first acceptance
test is the earlier sign reversal, with independent gain and noise checks,
not an extrapolation of a numerical tie.

## Files and replay

- [Frozen forecast](PREREG.md), [mathematical derivation](THEOREM.md),
  [physical mechanisms, falsifier and controls](PROTOCOL.md).
- [Lean source](src), [trust and scope](SCOPE.md), [kernel transcript](evidence/kernel.txt),
  [exact CPU transcript](evidence/rational.txt). The general equal-target
  extension and larger stress grid came **after** the frozen forecast.
- Python 3 standard library, no network, zero GPU:
  `python3 -B audit.py`; compare with `evidence/rational.txt`.
- Full replay: pinned Lean 4.36.0 and a matching prebuilt Mathlib checkout
  specified by `toolchain-lock.json`. Put its Lean binaries on PATH and run
  `MATHLIB_ROOT=/path/to/mathlib4 python3 -B verify.py` from this directory.
  Check integrity with `sha256sum -c SHA256SUMS`.
- This is not a measured effect in EM-FloatFormer, a hardware acceptance,
  a claim of literature priority, or a theorem for all dynamical systems.
  The physical realizations deliberately implement the same sufficient
  moment law. The analytical transfer criterion explains when the
  calibration decision carries across them and what would falsify it.

