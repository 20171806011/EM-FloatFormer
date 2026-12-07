# Meter design: four unequal blocks cancel quadratic drift

**Result.** For two modes with equal total exposure on a single cumulative
energy meter, the first *equal-block* binary schedule that cancels every
quadratic common power background has eight blocks. There are exactly two,
differing only by reversal of the labels. With unequal durations, four
blocks suffice and are necessary. This reduces the worst-case endpoint
rounding allowance for a quadratic-cancelling schedule from 6q to 4q,
where q joules is the meter quantum. Not an energy measurement.

Let T be the total run time, and let w(t) be +1 in mode A, −1 in mode B.
Read cumulative energy at every boundary, and compute
$D=\sum_i w_i(C_{i+1}-C_i)$.
A common power background contributes $\int_0^T w(t)b(t)dt$. For four
unequal blocks use ABAB, with switch times
$a=(2-\sqrt{2})T/4,\ T/2,\ T-a$.
Each mode runs for T/2 and sees the same multiset of short and long
durations. At T=20 min the switches are at approximately
2:55.736, 10:00.000, and 17:04.264 from start.

| Design | Cancels degrees through | Endpoint rounding allowance | Remaining smooth common drift bound |
|---|---:|---:|---:|
| Equal ABBA, 4 blocks | 1 | 3q | $T^3\sup\lvert b''\rvert/32$ |
| Unequal ABAB, 4 blocks | 2 | 4q | $T^4\sup\lvert b'''\rvert/384$ |
| Equal ABBABAAB, 8 blocks | 2 | 6q | $T^4\sup\lvert b'''\rvert/512$ |

A three-switch design minimizes the rounding allowance among binary
piecewise-constant schedules that cancel degree 2, under the model
that endpoint errors may vary independently within half a quantum.
A switch contributes a coefficient of magnitude two, and each endpoint
contributes one. Thus for s switches, the componentwise-box allowance
is (s+1)q. Extra reads during a constant mode have zero coefficient.
Real quantization errors can be correlated; the box is not a measured
error distribution. The two quadratic-cancelling designs trade meter
rounding against residual drift: the unequal four-block upper bound is
smaller precisely when $T^4\sup\lvert b'''\rvert < 3072q$, comparing
only the two listed terms with exact switches.

## Proof and scope of verification

* Cancellation is equivalent to the first three signed block integrals
  of $1,t,t^2$ being zero. For the unequal schedule, use the time unit
  T/4: the boundaries are $0,2-\sqrt{2},2,2+\sqrt{2},4$.
  The sums of signed endpoint power differences for powers 1–4 are
  $0,0,0,-16$; divide by the power and restore units. In particular
  the cubic background contrast is $-T^4/64$ for $b(t)=t^3$.
  Necessity of at least three switches holds without equal durations:
  multiply the factors $t-t_i$ at all switches and choose its
  overall sign to agree with w. Its weighted integral is strictly
  positive, so a schedule with at most two switches cannot annihilate
  every quadratic. The equal-block count is exact enumeration of
  all binary sequences of length 1–8, with positive block lengths.
* The primitive $K_j(t)=\int_0^t (t-u)^{j-1}w(u)du/(j-1)!$
  has the required zero boundary traces when lower moments vanish.
  Thus the drift contrast equals $(-1)^j\int K_j b^{(j)}$.
  For four equal blocks, $K_2$ is nonnegative: its first half is
  $t^2/2$ up to the first switch h=T/4 and
  $t^2/2-(t-h)^2$ up to T/2; the second half is the reflection.
  Its area is $T^3/32$ by applying the identity to $t^2/2$.
  The eight-block schedule has opposite copies of the equal
  four-block weight, each over T/2. Its $K_3$ is the integral of the
  four-block $K_2$ over $[t-T/2,t]$, with zero extension.
  This is nonnegative and has area $T^4/512$.
  For the unequal schedule the kernel $K_3$ is symmetric by
  antisymmetry of w and the zero moments. On its first half it is
  $t^3/6$ up to a and then
  $[t^3-2(t-a)^3]/6$. This is nonnegative since
  $(t-a)/t\le1-2a/T=1/\sqrt{2}$. Its area from the cubic contrast
  is $T^4/384$. Constant derivatives of the indicated order attain
  these drift bounds; that says nothing about an actual device.
* If the outer switches both move symmetrically to $a+\delta$ and
  $T-a-\delta$, with the midpoint exact, equal duration is preserved.
  If $\lvert b'\rvert\le L$, the extra absolute background contrast
  is at most $2L[(T-2a)\lvert\delta\rvert+\delta^2]$, by pairing the two shifted
  strips in time. General timestamp and instrument lags, mode-specific
  warmup, missed requests, and abrupt load changes are not covered.

The Lean kernel checks 10 declarations: exact coefficient-pair moments
over $\mathbb Z[\sqrt{2}]$, exhaustive equal-block counts, and bounded
signed sums for endpoint errors. The mapping from coefficient pairs
to analytic integrals, arbitrary-switch necessity, smooth derivative
bounds and perturbation argument are written proofs, not Lean theorems.
The independent Python check uses exact integer and rational arithmetic.
No `native_decide`, new axioms or Mathlib dependency.

```bash
# Lean 4.19.0 (6caaee842e94)
lean --trust=0 -DwarningAsError=true Meter.lean | diff -u axioms.txt -
python3 check.py | diff -u check.txt -
```

## Use as a preflight, not as an energy result

At 30 W over 10 minutes per mode, a 0.34% change is 61.2 J. On a
hypothetical meter quantized at 0.01 Wh = 36 J, even linear ABBA has a
108 J worst-case rounding allowance before drift. Switching more
cleverly does not fix a coarse meter. Start with the larger
anchor/no-anchor contrast from the [WiAR replay](https://github.com/20171806011/EM-FloatFormer/blob/f29375cb9487c0f6182da27cdebdd99614a0a79c/research/dec06_wiar_shaped_update/README.md),
run an all-A sham, and preserve raw endpoint readings with request IDs,
latency and correctness. Gross joules per qualifying answer requires the
actual denominators: if the modes complete different numbers correctly,
a ratio contrast is not guaranteed to cancel the common background.
No hardware readings, energy savings, or specific device suitability are
asserted here.

Prior art: [NIST drift elimination](https://www.itl.nist.gov/div898/handbook/mpc/section3/mpc342.htm);
the same nonuniform switches are the three-pulse [Uhrig timing](https://arxiv.org/abs/quant-ph/0609203).
The application here is a cumulative-meter precision comparison, not a
claim of novelty for the sequence. [MLCommons describes an instrumented
AC measurement setup](https://docs.mlcommons.org/inference/power/).
