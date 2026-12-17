# Q2: two receiver clocks, two possible Hz bands, and one coherent timing bridge

**Result.** A shared rate ratio, an SI timebase, and inter-window phase coherence are three different receipts. After exact complex phase slopes from two clocks leave two disjoint **frequency bands**, the best single coherent phase bridge with delay at most $T$ has minimum cross-band separation
$$\min\{gT,\; g/(g+W)\}quad\text{turns},$$
where $g$ is the gap and $W$ is the distance between the most distant endpoints. The optimal delay for band classification is $D_*=\min(T,1/(g+W))$. An adversarial phase error exactly half this separation already permits the same report in both bands. The delay maximizing **band separation** can nevertheless fail an Hz-precision target that a longer, deliberately wrapped delay achieves at the same read and error budget.

## 1. Exactly what survives in the old data

There is one stable analytic complex tone at unknown physical signed baseband offset $f>0$ in a bounded SI prior $P=[f_-,f_+]$. Positivity is a chosen fixture; it is not inferred from a principal phase. The two windows use constant but independently uncertain rates $F_i\in I_i\subset (0,\infty)$, two or more nonzero samples each, known forward I/Q time convention, and independently arbitrary start phases $c_i$. The offset refers to the **same known frequency origin**: between-clock unknown LO frequency differences or a drifting source are excluded. For an intentionally undersampled arm, the analog input must actually pass both candidate bands without a receipt distinguishing them. A certified analog filter eliminating one band already changes $P$.

The exact consecutive-sample phasor ratio is $\exp(2\pi i d_i)$, $d_i\in[0,1)$, with full window $x_i[n]=\exp(2\pi i(c_i+n f/F_i))$ at unit amplitude. All of the complex bytes, not just the summarized ratio, are compatible precisely when
$$a_i=d_i+k_i=f/F_i,\qquad k_i\in\mathbb Z,\quad a_i>0.$$
Necessity already follows from the first ratio. Conversely, use the old initial phase in each window. At physical start time $t_i$, choose the receiver reset to make $c_i=f t_i+\text{reset}_i\pmod1$. Then every sample in either candidate history is equal, for any window lengths, even if the start times are published in SI seconds. Without relative reset calibration, simply subtracting two window starts still includes an arbitrary unknown phase. This is an observation equivalence, not a consequence of an imperfect decoder or short observation.

**Exact finite compatibility rule.** For each pair $(k_1,k_2)$ keep the interval
$$P\cap a_1 I_1\cap a_2 I_2.$$
If a simultaneous independently bound relative-rate interval $J_\rho$ is also available, discard the pair unless $a_1/a_2\in J_\rho$ (the convention is $\rho=F_2/F_1$). The finite union of the remaining nonempty intervals is the full possible Hz set. Every point in a retained interval has the constructive rates $F_i=f/a_i$. This uses no hidden correlation between the clock errors; a different joint calibration constraint must be enforced separately. A prior containing zero would also check $f=0$ separately, requiring both residues zero.

For **exact** $\rho=p/q$ in least terms, the compatible lifts $f/F_1$ are either empty or a single affine lattice $a_0+p\mathbb Z$, restricted by positivity, bounds, and the prior. Subtract two solutions: $q\Delta k_1=p\Delta k_2$, hence $p\mid\Delta k_1$ by Bézout, and changing lifts by $(p,q)$ gives another solution. The remaining absolute scale lies in $I_1\cap (I_2/\rho)$, so a chosen positive lift $a$ still gives the Hz interval $P\cap a[I_1\cap(I_2/\rho)]$. For an exact irrational ratio there is at most one common lift, yet that lift still does not give the SI frequency from a nontrivial, untruncated scale interval. This exact irrational case is an algebraic limiting distinction, not a claim about engineering certificates. For uncertain ratios use the finite compatibility rule, not the irrational argument. For already absolute-calibrated clocks, this lattice is the usual multirate aliasing mechanism (see [Li, Liang and Xia's original reconstruction paper](https://www.eecis.udel.edu/~xxia/LiLiangXia.pdf)); the two-band design below addresses what that mechanism does **with a remaining SI scale interval**.

| Additional receipt | What it can fix | What it need not fix |
|---|---|---|
| Reuse both whole old tapes, or add an SI timestamp through an arbitrary reset | Neither missing degree of freedom in the counterexamples | No old computation can distinguish identical input. |
| Shared tick ratio, even exactly | Restricts alias pairs; may identify the dimensionless lift | Common SI scale survives. A coherent phase lag specified only as a number of device-1 periods depends on $f/F_1$, not on the SI scale. |
| One absolute-rate certificate **with** exact relative rate (or an SI timing gate counting ticks at both clock epochs) | SI scale of both slopes | An integer alias lattice can survive even with both rates exact. |
| One genuinely coherent phase difference at a designable SI lag | Can separate the bands and certify a specified Hz tolerance below | Must have calibrated relative phase and certified lag; noisy one-scalar comparison does not give exact continuum Hz. |

## 2. One legal bridge, exact band threshold and decoding

The extra read compares the **same stable physical offset** at two coherent instants separated by a chosen independently SI-traceable delay $D\in[0,T]$. A continuous phase-coherent reference sampler (or an independently validated common path/relative-reset correction for the chosen pair) gives a single scalar $y\in\mathbb R/\mathbb Z$ with circular distance $\|y-fD\|_{\mathbb R/\mathbb Z}\le\eta$, in turns. One scalar means both necessary phase endpoints have to be supplied/bound; it is not a claim one uncalibrated sample is enough. The lag selection is fixed given the old compatible set, before this report. Errors are bounded rather than independent or stochastic. $D$ is exact in the theorem. Known upper uncertainty $\Delta_D$ can be charged conservatively by adding $f_+\Delta_D$ to the circular error allowance. Two raw endpoint errors, a residual reset error, or phase slips also need an independently justified aggregate bound; they are not zero because timestamps match. No hardware bridge is implemented here.

Suppose the Hz set is precisely two closed intervals $C_0=[l_0,u_0]$ and $C_1=[l_1,u_1]$ with $u_0<l_1$. Put $g=l_1-u_0>0$, $W=u_1-l_0\ge g$. Cross-band frequency differences are **exactly** $[g,W]$. At lag $D$, the worst pair has circular separation
$$m(D)=\min_{g\le x\le W}\|Dx\|_{\mathbb R/\mathbb Z}.$$
Two closed error arcs of radius $\eta$ share a report iff their centers are at distance at most $2\eta$ (take the midpoint of a shortest arc). When $\eta\ge 1/4$ distinct centers always have such a report. Thus perfect band identification is possible iff $m(D)>2\eta$, including strictness at the equality boundary.

**Global delay optimization.** For any $D$, $m(D)\le gD\le gT$. If $[gD,WD]$ contains an integer then $m(D)=0$. Otherwise it is in one interval $(n,n+1)$ for a nonnegative integer $n$. At both endpoints the margin $m=m(D)$ implies $n+m\le gD$ and $WD\le n+1-m$. Multiply by $W$ and $g$, eliminate $D$, and obtain
$$ (g+W)m\le g - n(W-g)\le g.$$
At $D_*\le 1/(g+W)$ the zero-winding interval has $m(D_*)=gD_*$, attaining both bounds after taking the minimum. If $T=0$ the margin is zero. There is no tighter solution hidden in a later winding. The condition on the **allowed phase error** is $2\eta<\min(gT,g/(g+W))$. This is a minimax guarantee over all frequencies in the admitted bands, not a probability of aliasing or a fitted field SNR.

**Contrast with already fixed clocks.** For $m\ge2$ equally spaced **points** $f_0+jB$, $0\le j<m$, the exact maximum separation in one phase report with $D\le T$ is $\min(BT,1/m)$. The first pair bounds it by $BT$ and the smallest circular gap among $m$ points is at most $1/m$ (coincident points give zero). Choose $D=\min(T,1/(mB))$: the forward gaps are $BD$, and the closing gap $1-(m-1)BD$ is at least $BD$. For two actual uncertain bands, $W>g$ and the unconstrained margin is strictly less than $1/2$. One cannot use the separated centers or exact-clock point theorem in place of the band minimum.

## 3. Exact decoder and finer Hz targets

For an observed circular $y$ and $D>0$, intersect each band with all lifted intervals
$$[(y+k-\eta)/D,(y+k+\eta)/D],\qquad k\in\mathbb Z.$$
Only finitely many $k$ intersect the bounded prior. An empty set means the report violates this model. For a nonempty set, the midpoint between its infimum and supremum has the exact conditional minimax **absolute Hz** error, half its diameter. The midpoint need not itself be a compatible frequency; if the required output must be a feasible candidate, this loss optimization changes.

If both bands have width at most $2\varepsilon$ and $g>2\varepsilon$, the optimal band threshold is exactly the threshold for guaranteed $\varepsilon$-Hz estimation. The gap inequality is required: when $g=2\varepsilon$, those two endpoints can use the same answer. To cover **finer** goals, still restrict here to $g>2\varepsilon$, and set $w=\max_i(u_i-l_i)$. A colliding pair matters exactly when its gap is **strictly greater** than $2\varepsilon$. Thus prevent overlap for the closed cross differences $[g,W]$, and, when $w>2\varepsilon$, the intraband differences $(2\varepsilon,w]$. If $0\le\eta<1/4$, the full set of legal lags $0<D\le T$ is specified by integers $n,k\ge0$:
$$ n+2\eta < gD,\qquad WD<n+1-2\eta, $$
and, only when $w>2\varepsilon$,
$$ k+2\eta \le 2\varepsilon D,\qquad wD<k+1-2\eta.$$
Indeed, each difference interval multiplied by $D$ must fit in one gap of the union of closed forbidden phase neighborhoods $[j-2\eta,j+2\eta]$. The intraband lower inequality is weak because its limiting difference $2\varepsilon$ does not require distinction at all. A bounded lag makes the enumeration finite, though not under an asserted bit-polynomial bound. Designs with $g\le2\varepsilon$ can use the more general pair-overlap criterion directly rather than forcing the two band labels to separate. A nonzero continuous width and positive $\eta$ rule out exact ($\varepsilon=0$) recovery with a single finite lag.

## 4. Locked analytic example and what to ask in a real task

Use rates $I_1=[1000,1040]$, $I_2=[1490,1570]$ samples/s, certified $F_2/F_1=3/2$, prior $P=[100,4000]$ Hz and old slopes $d_1=1/4,d_2=1/6$. Lifts $a=1/4,13/4$ give exactly $[250,260]\cup[3250,3380]$ Hz. At exact $F_1=1000,F_2=1500$, **250 and 3250 Hz** share both complete tapes even if the rate metadata become perfect. In contrast, **250 at (1000,1500)** and **260 at (1040,1560)** show ambiguity in scale within a single alias band under the exact relative ratio. Both counterexamples retain their ambiguity with arbitrary independent reset at identical published start times. Both rates and tone are constant within each world.

For $T=2$ ms, $g=2990$, $W=3130$ and $D_*=1/6120$ s, the sharp cross-band margin is $299/612$ turns. At equality noise $299/1224$ turns, 260 and 3250 share a report. At the much smaller error $\eta=1/50$ turn, the maximum-margin lag still lets an entire 130-Hz band survive one report. It cannot guarantee $\pm20$ Hz. The longer lag $D=9/8000$ s (1.125 ms) has $[gD,WD]=[3.36375,3.52125]$, hence safely uses the fourth winding interval $(3,4)$; intraband widths satisfy $40D=.045\ge 2\eta$ and $130D=.14625<1-2\eta$. The same one-scalar budget now does guarantee $\pm20$ Hz. This is why optimizing alias margin alone is not a proxy for a task's target resolution.

**A field qualification, not a field result.** Retain the residue signs, valid sampling ticks, analog passband/alias prior, and error budget. Test an absolute-rate receipt independently of any phase bridge; verify the bridge's SI lag, coherent reference path and target stability, and invalidate it intentionally with an unknown per-window reset. Do not substitute digital resampling, nominal rates, copied I/Q, mere SI start timestamps, or another uncalibrated phase observation. A same-receiver bench litmus with a stable tone and a known antialias policy is a possible next control, not evidence of a cross-device implementation.

This complements the prior [Q2 phase-reset and alias-free rate fixture](https://github.com/20171806011/EM-FloatFormer/commit/75455d65a2441f4d3242a8d4e2c7c41de29bbf1f), the [alias-free clocked revision benchmark](https://github.com/20171806011/EM-FloatFormer/commit/e339fe85dafc7dbf5f45b7553e1eeb8648df31f7), [Q10's guarded operator-order test](https://github.com/20171806011/EM-FloatFormer/commit/ca6bf32f32741b793a8e88012f8712f9274e5855), and the [old-anchor/bridge phase-bit boundary](https://github.com/20171806011/EM-FloatFormer/commit/cf7591b333aeb7924f198411aa960bba2678c790). The new test is the full-band delay optimum **with** uncertain SI scale and the possible reversal between alias robustness and precise Hz readout. This is not an unknown-LO, noisy slope, multi-tone, or in-field identification theorem, nor a claim that the simple known-rate Chinese remainder relation is new.

## Reproduction / proof scope

```bash
python3 -B verify.py | cmp - exact-check.txt
lean --version
lean --trust=0 -DwarningAsError=true CrossClockAlias.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

The exact rational checker constructs identical analytic phase tapes and canonical I/Q bytes for the two obstructions, audits affine breakpoints for the global optimum, and uses an independent intersection-with-forbidden-arcs checker at boundaries and in interiors for the Hz-target condition. It also checks the posterior decoder. Lean 4.19 kernel-checked 11 integer/scaled declarations: Bézout lattice algebra and attainment, whole tape invariance and arbitrary reset absorption, interval difference exactness, global winding inequality and zero-winding balance, common error reports and precision collision, concrete two-clock alias, and fixture inequalities. The real-circle geometry, interval-union reasoning and physical model-to-receipt binding are explicit written proofs/requirements, not all formalized end to end. Kernel output has no `sorryAx`. CPU/analytic only; no new RF captures, model calls, or deployment claim.
