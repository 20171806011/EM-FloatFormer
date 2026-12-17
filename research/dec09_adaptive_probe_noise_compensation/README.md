# Two adaptive coherent reads: common offset cancels, separate error has a square-root floor

**Result.** For the previously pinned product task and finite switching
protocol, an independently certified **shared post-projection scalar
offset** changes the optimal noise term from order $\sqrt{\eta}$ to
order $\eta$. The shared offset cancels in the fixed affine subtraction;
it still changes the first report used by the switch. Conversely,
separately bounded errors can be amplified by the large fixed coefficient
needed to emulate arithmetic. These are matching worst-case rates under
two explicit receipts, not measured device performance or energy.

## 1. Same acquisition and computation menus, only the error contract changes

Use [the noiseless switch protocol](https://github.com/20171806011/EM-FloatFormer/commit/2aeff26c)
on the previously frozen coherent task. An old sign and the query are
known, so fix the sign and write the target as $xy$ for an unknown
new real coherent state with $x^2+y^2\le1$. The same live amplitudes
are held across the two actual acquisitions. First receive
$\widehat x=x+e_1$. A controller chooses one of at most $K$
preregistered real unit directions $(a_i,b_i)$ using only this
first report and receives $r=a_i x+b_i y+e_2$. It may use a
threshold table; the decoder never receives its branch address.
It applies the fixed affine rule $c+\alpha\widehat x+\beta r$,
with $|\beta|\le G$. No read of total power, hidden status,
offset measurement, nonlinear feature or zero/dummy read is
supplied. Library size $K$ and coefficient cap $G$ are separate
resources. The construction bounds both coefficient magnitudes
by $G$, but the converse allows $\alpha,c$ unrestricted.

For a common normalized amplitude scale and $0\le\eta\le1/4$,
compare:

1. **Shared:** $e_1=e_2=e$ with $|e|\le\eta$. This models a
   scalar baseline offset **after** routing the physical projection,
   in the same signed real acquisition channel at unchanged scale,
   stable over both acquisitions regardless of the selected
   direction. That offset relationship must be independently
   qualified at the stated epoch. It is not implied by a shared
   timestamp, common oscillator, common physical phase or a
   projected additive vector. A generic shared gain or rotation
   does not satisfy this additive report identity.
2. **Separate bound:** all $(e_1,e_2)\in[-\eta,\eta]^2$ are allowed
   without a restriction linking them. This is a deterministic
   uncertainty box, **not** a claim of IID or random independent
   errors. It includes the shared-error sequences.

For best uniform absolute error with the respective receipts, the
bounds below have absolute constants:
$$
 E_{\rm shared}(K,G,\eta)
 =\Theta\!\left(K^{-1}+\eta+(1+G)^{-1}\right),\qquad
 E_{\rm sep}(K,G,\eta)
 =\Theta\!\left(K^{-1}+\sqrt{\eta}+(1+G)^{-1}\right).
$$
At $G=\infty$ take its reciprocal term to be zero and read the
optimization as an infimum over finite coefficients. We are not
claiming exact constants at nonzero noise. The first axis remains
the same fixed coordinate in both arms.

## 2. Common subtraction does not make the first-report switch exact

Use equally spaced midpoint centers $z_i=(2i+1-K)/K$,
$i=0,\ldots,K-1$, and fixed $H\in[1,G]$. Prepare
$(a_i,b_i)=(\sqrt{1-(z_i/H)^2},z_i/H)$, and select
the nearest center to $\widehat x$ with a fixed tie rule. Comparing
to the unchanging midpoint thresholds is sufficient. Reports
outside $[-1,1]$ already map to the corresponding end center;
the decoder is **not** given a clipped numerical feature.
The chosen center is within $1/K$ of the clipped report,
and clipping cannot move the noisy first report farther from
the actual $x\in[-1,1]$. Thus
$$|z_i-x|\le K^{-1}+\eta.$$

Use one fixed affine subtraction $H(r-\widehat x)$. Its exact error
is
$$
 (z_i-x)y+Hx(a_i-1)+H(e_2-e_1).
$$
Hence the absolute error is at most
$K^{-1}+\eta+1/H+H|e_2-e_1|$.
The last term **cancels on each selected branch** under the
shared receipt. The first term does not: the offset may have
selected a different unit direction. Under the separate bound
it pays at most $2H\eta$. Set $H=G$ for shared, and
$H=\min(G,\eta^{-1/2})$ for separate; when $\eta=0$ use the
noiseless rule. For $G<1$, a constant zero decoder (still with
two real reads) gives error $1/2$, which is enough for the
stated order. Constructed directions are unit, including a
possible repeated genuinely measured axis at center zero;
if that axis repetition is excluded, perturb that center and
take the infimum.

A small control makes the routing effect explicit. Use the prior
two switch directions $(4/5,\pm3/5)$, switch by sign of the
first report, and subtract using any one fixed rule with second
coefficient $5/9$ and opposite first coefficient. At
$(x,y)=(-1/32,1/2)$, a shared offset $1/16$ does cancel in
the difference of reports for the chosen axis, but it changes
the selected axis and the output by $1/3$ compared with zero
offset. This large change for a coarse switch is not an estimate
of the optimized error at every $\eta$.

## 3. Lower bounds tell the two error contracts apart

Both models include $e_1=e_2=0$. The previous weighted-cover
bound is $R_K\ge\sqrt3/(4K)$, and its finite-coefficient
obstruction gives $E_0\ge c_0/(1+|\beta|)$ for every
protocol, $c_0=3/512$. These lower bounds continue to apply.

**Separate-box square-root floor.** Restrict the adversary to
$e_1=0$. The switch is then the noiseless one, and for every
fixed state an endpoint of $e_2\in[-\eta,\eta]$ adds exactly
$|\beta|\eta$ to the absolute affine error. The supremum
therefore has lower bound
$$E_{\rm sep}\ge E_0+|\beta|\eta
                \ge c_0/(1+|\beta|)+|\beta|\eta.$$
For $0<\eta\le1/4$, split at $|\beta|=\eta^{-1/2}$: below it
the first term is at least $(c_0/2)\sqrt\eta$, and above it
the second is at least $\sqrt\eta$. Combine with the old
$K$ and $G$ lower bounds (a maximum is within a constant
of their sum). This lower bound includes arbitrary legal
rules for selecting the second axis from the first report.

**Shared-offset linear floor, even with an unrestricted decoder.**
Take any prescribed controller and force first report $1/2$ in
two worlds, so it chooses the same $(a,b)$ in both. If $b=0$,
use $x=1/2$, $y=\pm1/2$, $e=0$: both reports agree while
the product difference is $1/2$. Otherwise let $k=(1-a)/b$,
$h=\min(\eta,1/(4|k|))$ (use $h=\eta$ when $k=0$),
and $y_0=\operatorname{sgn}(k)/4$ with
$\operatorname{sgn}(0)=+1$. Set
$$
 x_\pm=1/2\pm h,\qquad
 y_\pm=y_0\pm kh,\qquad
 e_\pm=\mp h .
$$
Each world uses its one $e_\pm$ consistently on **both** reports.
Since $|x_\pm|\le3/4$ and $|y_\pm|\le1/2$, both live states
lie in the unit disk. The first reports agree at $1/2$ and
the second difference is $2h(a+bk-1)=0$. The true product
gap is $2h(1/4+|k|/2)$. It is at least $\eta/2$ if $h=\eta$;
otherwise it is at least $h|k|=1/4\ge\eta/2$. Thus even
access to the selected axis would not save that indistinguishable
pair, and the uniform error is at least $\eta/4$. Together
with $K$ and $G$ this matches the common-offset upper order.

## 4. What would need to be checked at the bench

Use identical unit directions, old signs, source amplitudes and
read budgets. Independently verify the **post-projection signed
baseline offset's** common or separate admissible structure
before interpreting the subtraction. Log the actual noisy
first report and switching decision for auditing, not as
additional input to the affine decoder. If the logged shared
quantity is instead an oscillator phase, an unknown projection-
dependent leakage, or an offset calibrated in another epoch,
neither justify exact cancellation nor promote the theoretical
$\eta$ rate into a device result. The formula above isolates what
a differential residual would affect, but gives no claimed
qualification of such residuals or actual hardware energy.

The previous [preselected one-target frontier](https://github.com/20171806011/EM-FloatFormer/commit/403966bd00e7d49a182b9572c29ffbc9965f621d)
and noiseless adaptive result describe different interfaces or
error conditions. [Common-noise parity](https://github.com/20171806011/EM-FloatFormer/commit/8c664c8e722dbf61bfaf5ffb9220c0f2245fb0f5)
cancels a discrete shared flip in a parity task; here cancellation
coexists with a noisy physical **choice of projection** and a
finite coefficient/readout tradeoff. [Joint-error certificates](https://github.com/20171806011/EM-FloatFormer/commit/6b45445)
price signed shared error loads in a fixed observation comparison,
without this forward switching mechanism. This is the bounded
adaptive-noise result only, not another Stage 10 or M7 release.

~~~sh
set -euo pipefail
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true CommonOffset.lean | cmp - lean-axioms.txt
! grep -E 'error:|warning:|sorryAx' lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Lean 4.19.0 checks ten core integer/scaled formulas including
clipping and the first-switch allowance, exact offset
subtraction, separate-error amplification, common-report
collision and its product gap, and the half-gap implication.
Disk feasibility for the real witness, the minimax rate
composition, and the physical noise qualification are written
proof/design. Exact rational replay checks compensated switch
reports under both error contracts, shifted-branch examples,
and two-world common-offset collisions across a broad finite
axis bank. No real capture, host, native edit, or device
measurement is part of the result.
