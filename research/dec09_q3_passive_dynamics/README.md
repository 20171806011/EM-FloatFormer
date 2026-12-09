# Q3/Q4: a delayed leak can make the wrong physical pole survive independent probing

**Decision.** Do not use a passed end-to-end dynamics fit, or merely an independent detector pilot, to assign a slow tail to the detector. In this controlled two-stage model, a one-sample delayed leak into the plant can reproduce the proposed detector diagnosis under every allowed terminal experiment. Instantaneous leakage is different: one signed two-tick waveform can cancel it using the same final scalar observation. The tolerable delayed leakage and the finite measurement margin are exact.

## 1. Controlled civilian dynamics, declared route, and two causes

Use one real phase-locked mode of a calibrated baseband measurement (e.g. a signed real quadrature with the other mode suppressed in the model). An actual internal plant state x and detector output y have stable scalar recursions
$$
 x_t=a x_{t-1}+u_t+\lambda_0 v_t+\lambda_1 v_{t-1},\qquad
 y_t=c y_{t-1}+x_t+v_t.
$$
The boundary receipt is a zero-state reset, known units and actual sample order, with $x_{-1}=y_{-1}=v_{-1}=0$; the eliminated recursion also starts with $y_{-2}=0$. Here u is the usual upstream drive, v is an independently commanded detector-side excitation that reaches its detector summing node before the sample, and the two $\lambda$ terms model bounded leakage into the plant at the displayed ticks. Use $|\lambda_i|\le\ell_i$ with independent admissible bounds on the two unknown real constants (no probabilistic independence claim). These constants are fixed within each candidate setup and do not adapt to v. Negative signed leakage is allowed in this coherent scalar model; if a device has one-sided or independently known leakage, use the corresponding narrower calibrated interval. State x is **not** available to the terminal reader; a logged drive/side channel that independently reveals x would change the comparison. Later we explicitly price one such kind of extra observation.

The two rival physical assignments are $(a,c)=(r,s)$ (detector is the slow stage) or $(a,c)=(s,r)$ (plant is the slow stage), for independently declared candidate poles $0\le r<s<1$. Set $\Delta=s-r$. The order of the physical elements is known and unchanged; it is which element owns which time constant that is uncertain. The end-to-end fit is otherwise exact for both candidates. We do not estimate that the unordered poles are known exactly from a short noisy record; candidate-fit uncertainty would need addition to the report sets.

With lag operator z and matched zero states, $H=(1-rz)^{-1}(1-sz)^{-1}$. Algebraically eliminating x gives the terminal law
$$
             Y=H\big[U+ (1+\lambda_0+(\lambda_1-a)z)V\big] .
$$
In particular when v=0 both causes give **the same waveform under every upstream drive**, not just a scalar state-locked regression fit. Even if upstream inputs depend on past *terminal* observations, the two worlds replay the same input history by induction. This separate claim does not cover a feedback controller that sees hidden x; such a controller may already supply an internal measurement.

A perfect same-tick detector calibration alone is not a phase/tail receipt: with a v impulse and u=0, the zero-lag report is $(1+\lambda_0)v_0$ in either world. It neither measures $\lambda_1$ nor tells which pole is slow.

## 2. What no terminal probe can repair

Writing $\kappa=\lambda_1-a$, the entire terminal experiment factorizes through $(\lambda_0,\kappa)$, because H is the same. Under the two cause assignments the $\kappa$ intervals are $[-r-\ell_1,-r+\ell_1]$ and $[-s-\ell_1,-s+\ell_1]$. They intersect iff
$$
                         \Delta\le2\ell_1 .
$$
When they intersect choose fixed leakage values in the two candidate worlds with the same $\kappa$ and $\lambda_0$. This gives identical noiseless reports for **every** sequence of detector pilots and upstream inputs. The identity persists under adaptive experiments that only see those reports (choose the same admissible measurement errors if needed), not a lack of statistical power on one bad pilot. Infinite precision, more upstream excitation or repeated terminal reads cannot remove it. If one fits this response while incorrectly setting the delayed leak to zero, the apparent detector pole is $(r+s)+\kappa=c+\lambda_1$. Thus an observed change in that apparent pole can be produced by changing delayed coupling **without swapping either actual pole**. This is a controlled false diagnosis mechanism, not just a poor passive predictor. Conversely, if $\Delta>2\ell_1$, a terminal experiment exists that identifies the cause in the exact model, even if $\lambda_0$ is unbound: use the notched two-tick construction below with the required transient weights.

## 3. One finite-energy terminal sample and an exact nuisance notch

For the **one-terminal-read comparison**, fix u=0, a predeclared horizon T, and choose known signed v at ticks 0 through T with $\|v\|_2^2\le E$. Reset and clock binding are separate experimental requirements. The probe is chosen before observing this trial's dynamical reports. Let $h_j=\sum_{k=0}^j r^ks^{j-k}$ and define vectors $h=(h_T,\ldots,h_0)$ and $g=(h_{T-1},\ldots,h_0,0)$ (zero g for T=0). Put $A=h^\top v$, $B=g^\top v$. Only the scalar $y_T=(1+\lambda_0)A+(\lambda_1-a)B$ is newly observed. An error ball in this real scalar is $[-\eta,\eta]$, after any independently qualified scale/baseline correction. Both cause report intervals have halfwidth $\ell_0|A|+\ell_1|B|+\eta$; their nominal centers differ by $\Delta|B|$. All points in those intervals are feasible under the stated independent admissible boxes. Thus the same-probe comparison is guaranteed **iff**
$$
        (\Delta-2\ell_1)|g^\top v|-2\ell_0|h^\top v|>2\eta.
$$
At contact equality a common report prevents a guarantee. A single calibrated comparator bit at the midpoint of the two nominal predictions suffices in the strictly separated case; this counts one final observation, not an unpriced new raw path. The absolute error bound must hold *before* that comparator. An insufficient sensor calibration, saturation or a fixed wrong threshold is not covered.

Write $d=(\Delta-2\ell_1)g$ when $\Delta>2\ell_1$. Then the **best available gap before measurement error** at horizon T and drive budget E is exactly
$$
             \sqrt E\ \operatorname{dist}\big(d,\ [-2\ell_0,2\ell_0]h\big).
$$
To see this, flip the sign of v if needed to make $d^\top v\ge0$. For any $\gamma\in[-2\ell_0,2\ell_0]$, the gap is at most $(d-\gamma h)^\top v\le\sqrt E\|d-\gamma h\|$. Let $\gamma_*$ be the nearest point's coefficient (clamped orthogonal projection onto that segment), and $w=d-\gamma_*h$. Take $v=\sqrt E\,w/\|w\|$ when nonzero. Projection gives $\gamma_* h^\top w=2\ell_0|h^\top w|$ (either zero inner product or the corresponding boundary sign), so equality holds. If w=0, zero gap is attainable by v=0. T=0 is uninformative because g=0. For $\ell_0=0$ the optimum is simply a matched delayed-impulse weight, $\sqrt E(\Delta-2\ell_1)\|g\|$. For unbounded instantaneous nuisance one can deliberately set $A=0$, preserving nonzero $B$ at T≥1, since g has last entry 0 and h last entry 1. The design requires signed, calibrated command values and the ability to issue the final tap before its sample; with a restricted finite DAC use the displayed gap for its actual permitted waveform. These are one-new-output comparisons, not statements of optimality for arbitrary extra read budgets.

**Concrete fixed-level example.** Take $r=1/4,s=3/4$, $\ell_0=\ell_1=1/8$, T=1, E=2, u=0. Here $h=(1,1)$ and $g=(1,0)$. Any single pulse $v=(A,0)$ gives noiselessly touching report intervals, since the instantaneous halfwidth adds the remaining $\Delta-2\ell_1$ separation; a pulse $v=(0,A)$ is trivially blind. The same two ticks and **one** final read with the signed command $v=(1,-1)$ cancel instantaneous leakage. This gives respective intervals $[-3/8,-1/8]$ (slow detector) and $[-7/8,-5/8]$ (slow plant) before error. The gap is $1/4$, the optimum under the stated budget; an ADC comparator at $-1/2$ succeeds iff $\eta<1/8$. It uses two signed calibration taps, not two final reads, and only exact finite command levels. In particular a same-tick gain check plus a large unipolar residual is not a substitute for this test.

## 4. What independent route evidence buys

When the delayed intervals overlap, add a **genuine independent plant-path observation** of the delayed coefficient $Z=\lambda_1+e_x$ to radius $\xi$. For one concrete normalized receipt, rule out instantaneous leak, use u=0 and a known nonzero v at t=0 only, and independently read $x_1/v_0$. Then $x_0=0$, $x_1=\lambda_1v_0$, so the tap measures exactly the delayed coupling and not whichever plant pole happens to be present. If instantaneous leakage is present, $x_1$ also contains $a\lambda_0v_0$; merely knowing the commanded v or its instantaneous gain doesn't justify using that same tap formula. Isolate the delayed component with a separately witnessed upstream summing node or change the calibrated model. A terminal self-report of the command is not a plant observation.

For $\lambda_0=0$ (or if its term is independently removed from the terminal contrast), normalize the terminal result by its known $B\ne0$ to measure $\kappa$ with error radius $\eta/|B|$. With the separate calibrated leak report Z, the joint reply sets are disjoint **iff**
$$
        \Delta>2\min(\ell_1,\xi)+2\eta/|B| .
$$
Two candidate parameters agreeing with a possible Z differ by at most $2\min(\ell_1,\xi)$; choose opposite deviations of that size (or just enough to cancel $\Delta$) in the two admissible leakage intervals to attain the closest terminal gap, then use a midpoint common report if it closes. Thus the independent tap's resolution replaces the original unmeasured coupling width, rather than merely providing another synchronized terminal trace. Count the extra instrument reading and its calibrated normalization separately. If the terminal baseline has an unknown common additive pedestal instead of a qualified reset, a genuine matched $+v/-v$ pair can cancel it by half-difference but costs two physical runs and reads with verified shared pedestal; the one-read theorem does not include that extra resource or a drifting pedestal.

**Acceptance implication.** Before assigning which physical stage caused a tail, lock the old upstream fit, local command arrival at each calibrated sum node, and a delayed-leak bound, all in the same units and true clock. A direct feedthrough pass does not bound a one-tick cross-route. If the bound permits overlap, report ambiguously assigned poles or obtain a calibrated internal plant-path witness. If it permits separation, use the scored terminal interval and a matched notch if needed; do not attribute the entire apparent pole movement to the detector. The conclusion is limited to these two fixed causal hypotheses and stated route model, not arbitrary two-filter inverse problems.

**Relation.** [Dynamic network identifiability with partial excitation and measurement](https://www.repository.cam.ac.uk/items/b1e4f4bf-aa49-456e-961a-f22b5f054bf8) studies which LTI modules can be identified under different access patterns. The project already treated [mixed-reference amplitude cause](https://github.com/20171806011/EM-FloatFormer/commit/e95e337b59f87321b498aa3608ef7dbddf668685), [scalar reciprocal cause and taps](https://github.com/20171806011/EM-FloatFormer/commit/e66b8c36d4a7ad7d03256c83b2623e83ac432c73), [clocked revision](https://github.com/20171806011/EM-FloatFormer/commit/e339fe85dafc7dbf5f45b7553e1eeb8648df31f7) and [order-sensitive coherent transfer](https://github.com/20171806011/EM-FloatFormer/commit/2ee6d27230f11e7822cc7d34e826173f58ee863a). We do not claim a new fact about commutative cascades, persistent excitation, or generic observability. The new result is the one-tick leakage matching the causal pole contrast, the exact route/witness margins, and the finite two-tap command that rejects the distinct instantaneous nuisance with the same terminal read.

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true PassiveDynamics.lean | cmp - lean-axioms.txt
! grep -qi sorry lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Lean 4.19.0 checks ten finite/integer statements: stage elimination, swapped update invariance, direct-gain blindness, exact leakage and tap intersections in scaled coordinates, instantaneous correction, touching intervals, a two-tap square identity, signed pedestal cancellation and the rational counterexample. The real projection optimum and physical readout interpretation are written proofs, not end-to-end formalized. Exact Fraction replay checks the two-stage vs eliminated recurrence, exact cross-world aliases, valid waveforms/projection, independent tap intersections and the rational two-tick separation. No real receivers, data, model run, hardware or timing/energy measurement.
