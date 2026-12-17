# Q19: a six-slot crossover separates treatment from warmed-state wall draw

**Result.** An ABBA quartet can establish a history-averaged
energy difference without establishing a saving after *either*
specific predecessor or under sustained use. The failure is
exact even without meter noise. In a bounded first-order
wall-energy model, the shortest balanced panel that identifies
those three distinct effects uses six equal-duration slots.
Starting after A, **ABBBAA** gives the sharp smallest maximum
component error over all twenty such schedules:
$$
 R_* = \min\{(21\eta+13\rho)/5,\;(24\eta+12\rho)/5\}\quad
 \text{joules per equal-answer slot}.
$$
Here eta bounds the error of one **cumulative boundary value**
and rho bounds the departure in one slot from the registered
drift/carryover model. The best contrast switches when
rho=3 eta. No wall meter was attached and no energy result was
measured.

## Fixed physical and scope contract

The machine, clock, meter domain, input sequence, numerical
output tolerance and allowed reads are identical; every scored
slot completes the same predeclared n certified correct
answers. If a slot misses its workload/deadline, the comparison
fails rather than dropping that slot. Each slot's scope is its
whole fixed duration T, including padding. Its expected
assumptions are not merely matching token count and timing.
Use whole-system wall energy only if a real wall meter with
that scope is qualified; the identical mathematical formula
on a package counter gives **package** joules, never whole-wall
or facility joules. For the latter, cooling, shared systems,
startup, preconditioning, pauses/resets and background outside
this metered scope all need a separately declared policy budget.

The pre-panel predecessor is actually run/verified A, not just
an order code. Each of the N slots has a label a_i in {A,B};
N=6 with three of each in the optimum. True slot energy is
$$
 Y_i=\theta_{a_{i-1},a_i}+\lambda i+r_i,qquad |r_i|\le\rho.
$$
The four transition means are arbitrary: the effect of A versus
B may genuinely depend on the predecessor. lambda is a
**common affine time drift**, constant within a panel, with
uncontrolled sign, not separate drift schedules for A and B.
Earlier history, nonlinear drift and load effects may be
absorbed only if their discarded effects satisfy the independently
attested rho bound. This is a first-order physical operating
envelope, not a claim that device heat has no longer memory.
The contract permits the residuals anywhere in their box and
does not assert stochastic independence. A transition is
one standard slot after an immediately preceding standard
slot, not arbitrary temperature states having the same label.
For repeated panels, theta is stable when comparing the same
operating envelope, while the common drift may differ by panel.

An uninterrupted meter with certified common boundary samples
records C_i=sum_{j<=i}Y_j+e_i plus an arbitrary base, |e_i|<=eta,
using **the same C_i** as prior end and next start. There are
no hidden gaps, resets, scope changes, or clipping in this
ideal contiguous design. This is an unknown deterministic
bounded error model, which includes a half-tick bound for
nearest-grid readings under exact time binding. For actual
nearest-grid rounding the extremal worlds below can target
an identical grid point at every boundary and approach the
supremum without relying on rounding ties. If a physical
receipt provides only uncertain before/after brackets, it may
be used only by deriving a certified single representative and
error for each genuinely shared boundary, or using the
separate-boundary comparison below. Never infer the common
sample from close timestamps alone.

Targets are three different B-minus-A differences:
$$
 d_A=\theta_{AB}-\theta_{AA},\qquad
 d_B=\theta_{BB}-\theta_{BA},\qquad
 s=\theta_{BB}-\theta_{AA}.
$$
The first two compare the immediate policy **conditionally on
a matched predecessor**. The last compares sustained
single-policy adjacent slots under the stated first-order
model, not the initial switch and not long-run thermal
equilibrium beyond that model. Report all three in J/n;
negative favors B. A conservative certificate requires the
desired upper endpoint to be strictly negative: no
significant wall saving is implied by the corresponding
runtime, access count, or nominal facility load alone.

## A sharp zero-noise failure of an ordinary quartet

After A, ABBA observes AA, AB, BB, BA at times 0,1,2,3.
For any d, increasing lambda by d and subtracting d times
the cell's observed time from its mean leaves every true slot
(and every cumulative record) unchanged. The targets shift
by (-d,+d,-2d); their history-average (d_A+d_B)/2 is fixed.
E.g. measured slot totals (100,98,98,100) agree with all
these positive synthetic cost worlds, writing coefficients
as (AA,AB,BA,BB,lambda):

| World | Coefficients | d_A | d_B | s |
|---|---|---:|---:|---:|
| no drift | (100,98,100,98,0) | -2 | -2 | -2 |
| falling drift | (100,101,109,104,-3) | +1 | -5 | +4 |
| rising drift | (100,95,91,92,+3) | -5 | +1 | -8 |

ABBA's usual -1/2,+1/2,+1/2,-1/2 slot contrast correctly
reports the average -2 in all three worlds, not a
predecessor-robust or sustained saving. The alias can be
scaled into arbitrarily small positive drift/transition
bounds around a common high baseline. A balanced four-slot
panel that omits one transition cell cannot identify all
three targets either. If it includes every cell, each is used
once at a distinct time and the same drift gauge changes
the sustained contrast. Thus fewer than six equal-count
slots cannot identify the joint target. Five slots such as
AABBA with start predecessor A could identify it but are
unbalanced, charging one extra A workload. Repeating the
identical separately started quartet with bounded but unknown
deterministic drift does not by itself give a shrinking
worst-case interval; the same colliding worlds can all
repeat. A set of *different* qualified histories can remedy
the identifiability problem; no optimality is claimed
against arbitrary multi-panel or adaptive designs.

## Exact six-slot radius and calculation

Write X for the slot design matrix: four indicators for the
ordered predecessor/current cell, plus time i starting at 0.
Let D difference consecutive cumulative endpoints. Weighted
differences with X^T w = c estimate target c^T theta (with
a zero lambda-coordinate). The exact error support bound is
$$
 r(w)=\eta\Bigl(|w_0|+\sum_{i=0}^{N-2}|w_i-w_{i+1}|+|w_{N-1}|\Bigr)
      +\rho\sum_i|w_i|.
$$
The first term is derived by telescoping, not by treating
the two errors on every slot as independent block errors.
For ABBBAA, following A, the transition cells are
AA,AB,BB,BB,BA,AA. Useful weights and their worst errors:

| Requested contrast | Slot weights in this order | Error radius |
|---|---|---|
| d_A | (-4,5,0,0,0,-1)/5 | 4 eta+2 rho |
| d_B when rho<=3 eta | (-3,0,5,5,-10,3)/10 | (21 eta+13 rho)/5 |
| d_B when rho>=3 eta | (-1,0,0,5,-5,1)/5 | (24 eta+12 rho)/5 |
| s | (-1,0,1,1,0,-1)/2 | 3 eta+2 rho |

Both nonbinding components have radius <= R_*. We judge the
maximum absolute error across all three coordinates, not
their sum or an average that could conceal one unstable
contrast.

**Lower bound for any report-based estimator.** Let
U=D[-eta,eta]^(N+1)+[-rho,rho]^N be the centered noise set.
If the target lies outside the row space of X, a parameter
null vector changes it and keeps the entire noiseless
record fixed. Otherwise an exact minimax radius is
$$
 \sup_{h:Xh\in U}|c^Th|
 =\min_{w:X^Tw=c}\;\sup_{v\in U} w^Tv .
$$
For the lower bound on the left, perturb a common positive
baseline by plus and minus h, with opposite noise choices.
They produce the same cumulative records and must incur
error at least half their target separation. The initial
counter offset agrees because it is not an estimand. The
equality is finite-dimensional linear programming duality:
the functional on image(X) has norm given by the first
supremum in the gauge of the symmetric convex body U;
extend it to the ambient data space with the same norm.
U has interior if either bound is positive; if both vanish,
use exact rank. The extension is w and its support is
precisely r(w). Equivalently it follows from the dual of the
bounded-box linear program. Estimating the three targets by
their individual optimal forms attains the maximum of their
three radii also under the common noise box; a worst
component already gives the corresponding lower bound.

The unrestricted mean/drift calculation is valid in a
finite positive-energy envelope broad enough to contain the
low-amplitude hard pair, not only at infinite temperatures
or arbitrary platform power. Let B0=rho+2 eta. On a
full-rank six-slot schedule, any Xh in U has per-slot size
<=B0. A repeated cell at slot separation at least one gives
|lambda_h|<=2 B0. On centering time at 2.5, every |theta_h|
is <=6 B0. A certified nuisance envelope that allows those
deviations about a common high baseline (and a positive
neighborhood even at B0=0 for identifiability questions)
already suffices for the minimax lower witnesses. Costs
can remain positive by allowing a baseline larger than
the uncertainty, within the declared scoped maximum.
For a smaller independently known drift/transition bound,
these exact radii may overstate optimal uncertainty; their
upper certificate is still valid. For an unobserved cell
the null-direction obstruction survives any nonzero local
transition freedom; permitting at least 6 B0 per transition
also retains the full schedule-comparison lower bound.

To see actual deterministic quantization rather than
postulate independent rounding errors, take a calibrated
nearest-grid counter of step 2 eta, choose the
baseline increment as a sufficiently large grid multiple,
and scale each hard perturbation by a factor strictly less
than 1. The ideal cumulative values in the two worlds can
be put on opposite sides of that exact **same** grid line
by deviations e_i obeying |e_i|<eta; choose the opposite
slot residuals from the noise representation. The model can
include the unknown true starting cumulative level, also in
the same first tick. All returns coincide with one grid
record and actual draw stays monotone/positive. Taking the
scale to 1 shows the same supremal minimax radius, regardless
of the declared rounding convention at ties. If the initial
true counter is externally known without error, or the meter
error model includes shared unknown bias of a special form,
that is a different, potentially sharper bound. At eta=0
the residual-only comparison is exact without quantization.
There is no IID estimator claim.

**Exhaustive exact design proof for six slots.** Of the 20
balanced orders after A, five omit a cell. In each remaining
order all four transition indicator columns are present and
a repeated cell makes the common time column independent,
so the solution w for each target is a one-dimensional
affine line. Its r(w) is a nonnegative convex piecewise-affine
function; a minimum is attained at a zero of a slot weight
or a cumulative stencil coefficient (a flat minimum also
meets an endpoint). The checker solves that line with
rational elimination and enumerates all such breakpoints
for all three targets. For each competing order there is at
least one target for which every candidate (u,v) cost
u eta+v rho obeys
$$
 u\ge21/5,\qquad v\ge12/5,\qquad u+3v\ge12.
$$
These three inequalities suffice for dominance of R_*:
check the endpoint rho/eta=0, the breakpoint 3, and the
asymptotic slope, with eta=0 handled by the slope inequality.
This certifies global optimality of ABBBAA in the stated
schedule class for every nonnegative eta,rho. The lower
certificate applies to nonlinear estimators by the preceding
same-counter argument, not just the printed contrasts.
Classical precedent for preceding-treatment effects is
[Williams (1949)](https://doi.org/10.1071/CH9490149);
this is the specific worst-box cumulative-meter design,
not a claim of inventing crossover designs.

## What interleaving or reset actually buys an operator

1. **Common boundaries matter.** If the scored windows
   instead have distinct endpoints and an allowed independent
   absolute error eta at each, the input nuisance for each
   slot is bounded by rho+2 eta, with no shared sample to
   telescope. The same six-slot calculation uses cumulative
   eta=0 and residual rho+2 eta, giving exact best common
   radius 12(rho+2 eta)/5 under that separate-endpoint box.
   For meter error alone the floors are 21 eta/5 and
   24 eta/5. This comparison presupposes equal scheduled time
   spacing and permits sufficiently large physical energy in
   any gaps for independent endpoint perturbations; it is not
   a claim about an arbitrary wall meter's time uncertainty.
2. **Reset is a different estimand as well as a cost.** If
   independent instrumentation certifies the same entering
   state before *each* metered exposure, the two reset-state
   means and the common drift replace the four transition
   means. Four equal-count slots in order ABBA have sharp
   best reset-state contrast error 3 eta+2 rho **if** the
   compared composite slots truly share boundaries under
   the contract. The exact enumeration of six balanced
   four-slot orders proves this lower bound. If the reset
   is external to the slots and breaks their common
   boundaries, the corresponding sharp box radius is
   2(rho+2 eta), not 3 eta+2 rho. Including the reset inside
   the metered composite slot counts its work/draw in the
   resulting comparison, and any arm/history-dependent
   reset cost must satisfy that model too. No reset design
   of this kind by itself identifies the two predecessor
   effects and the sustained contrast from unreset use.
   Price certified reset duration/energy, time guards and
   extra control work even if a secondary score reports
   only measured activation. A wait or idle padding is not
   evidence of reset.
3. **Use the existing receipt without upgrading its claim.**
   The public [490a7168 meter-ready adapter](https://github.com/20171806011/EM-FloatFormer/commit/490a71682ea1dd8d4cee02c8974d33d2f23ba808)
   already locks same correct outputs, captures work versus
   fixed slots, validates the cumulative units/clock
   brackets, and records AB then BA pairs with guards.
   Its full repeated panel can contain additional
   informative repeats; it is not asserted to be the
   underidentified four-slot toy. Its separated guards
   do not qualify a shared-boundary stencil by default.
   [42535e6](https://github.com/20171806011/EM-FloatFormer/commit/42535e6823a3a6412213801c7b4fc1c9726b4ea5)
   is an equal-outputs duration benchmark, not an energy
   receipt. Neither file proves the first-order model,
   actual reset or rho bound, or provides independently
   qualified facility energy. Calibration must bound
   longer thermal carryover and residual drift or leave
   the proposed predecessor/sustained claims unscored.
   Do not subtract a separate idle run by default or use
   favorable per-arm active spans in place of total
   equal-duration wall energy.

## Reproduce

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true MeterCarry.lean | cmp - lean-axioms.txt
! grep -Eqi 'sorryAx|warning:|error:' lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Use pipefail. The exact stdlib checker visits all twenty
orders, 251 six-slot and 38 reset-slot contrast breakpoints,
and 24 positive monotone fixed-grid colliding records.
Lean 4.19.0 checks thirteen declarations: the ABBA drift
gauge, key contrast identities, telescoping weight costs,
noise-ratio switch and hard-witness range, and the algebraic
endpoint dominance conditions. Rational enumeration, LP
duality, the physical nuisance qualification and quantizer
interior argument are separate from Lean's verified scope.
No actual measurements, hardware setup, native code edits,
model, external messages or paid operations were performed.
