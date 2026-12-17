# The price of a seventh label: noise order, feedback and calibration

[中文摘要](SUMMARY.zh.md) · [Verification and replay](VERIFICATION.md)

**Scope.** A finite analytic result and exact synthetic benchmark, not a
real instrument measurement. The same continuously distributed hidden
quantity persists through all measurements. Unlike a fixed-table compression
example, the lower bounds range over **all** adaptive command choices, all
finite-state update maps of the indicated widths, and independent randomized
tapes. We solve the three-read bottleneck in a neighborhood of resonance,
then extend it through later observations.

We start from the [continuous-query model at 83e20cb](https://github.com/20171806011/EM-FloatFormer/tree/83e20cbf7efd1f1ae64e90532674d671cd24decc/research/lv5-reverse-frontier-dec14/01-continuous-frontier).
Its equal-noise triplet at full capacity permits one exact posterior collision.
Its grid-dependent positive margin ruled out **fewer** than seven names.
Here we price the **seven versus eight** decision when exact equality is
gone. All deficits below are in **natural-log units (nats)**, relative to
the full-history adaptive balanced benchmark at the actual noise setting.

## A sharp witness

Let \(p=1/4,\ r=3/10\), use independent binary-symmetric read errors,
and allow deficit \(39/50000=0.000780\) nats. The first two read boundaries
require two and four labels. The third is the bottleneck.

| Clock or restriction | Exact minimum third-boundary labels |
|---|---:|
| \(p,p,r\), adaptive | **7** |
| \(p,p,r\), second command blind to receipt 1 | **8** |
| \(p,p,r\), third command blind to receipt 2 (receipt 1 still available) | **8** |
| \(p,p,r\), all uncompressed replies individually balanced given the past | **8** |
| \(p,r,p\), unrestricted feedback | **8** |

In particular **even perfectly balanced probes can be wrong for the
memory budget**. A deliberate, slight imbalance in the second read,
\(\Pr(Y_2=1)=319/640\), makes the decoder fit the seven-state target.
The all-policy seven-state optima are approximately 0.000778388899 and
0.000963318511 nats. A rational two-window design already attains
0.000778388933 or less in the first order. The inequalities are certified
without trusting decimal logs or floating-point optimization.

The distinction is in **number of labels**, not rounded bits: both seven
and eight need three standalone binary bits. The result is operational at
a seven-name interface, in larger products and under the repeated cuts below.

## A second separation: unknown calibration

Now \(r\) is fixed for the episode but unknown in \([1/4,3/10]\). There
is no separate calibration side channel. The order is known. At the new
tolerance \(183/100000=0.00183\) nats:

| Available calibration | \(p,p,r\) | \(p,r,p\) |
|---|---:|---:|
| Exact \(r\) given before the episode (each instance) | **7** | **7** |
| One controller, one decoder, uniformly for all \(r\) | **7** | **8** |

Of these two orders, only the middle placement requires extra memory when calibration is
withheld. The seven-state minimax values are in
\([0.0017948635,0.0017948637]\) and \([0.0018694305,0.0018694307]\);
eight states achieve \([0.0015691934,0.0015691939]\) as an enclosure of
the minimax optimum for either order. These tight enclosures use rational
designs sandwiching the optimum, not a fitted numerical search.
Even the narrower first tolerance works with *one fixed* seven-state
\(p,p,r\) decoder over \(r\in[0.288,0.30004]\).

## What is structural here?

- [Three-read theorem](LOCAL.md): the pointwise likelihood geometry has
  four competitive profiles. Two supporting planes, selected by which
  disagreement is cheaper, give a Gibbs tilt with matching two-window
  realization. No prescribed policy or list of all controllers is needed.
- [Fixed timing certificate](TIMING.md): actual rational commands,
  the two missing-feedback lower bounds, and a same-latent fourth-read
  test. A stale-median intervention on one of seven states changes the
  fourth reply probability from \(1/2\) to \(1037/1740\).
- [Calibration game](CALIBRATION.md): one unknown BSC use makes every
  fixed controller's expected score affine in that channel. A secant of
  capacity minus a tangent to the known-channel optimum gives the exact
  minimax solution. Includes a rational two-point lower witness.
- [Many-block law](COMPOSITION.md): unrestricted suffixes with sufficient
  width preserve the gap; under **global** \(7^j\) bottlenecks, perturbations
  of separated nominal triplets have additive exact optimal deficits
  without imposing local fanout by decree. The global perturbation radius
  is very small and depends on the finite horizon and nominal odds.
- [Verification boundaries](VERIFICATION.md): Lean kernel results,
  exact CPU claims and written steps are deliberately separated.

No external data, GPU, training, physical calibration, broad priority or
universal causal-sufficiency claim. In particular this is not a model of
unrestricted noisy global history mixing, nor a result about a single fixed
finite menu over an infinite horizon.
