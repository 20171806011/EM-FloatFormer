# Pass 4: simultaneous arbitrary interleaving, protected release, and a sharp pilot screen

My review separates the entropy bill, the predictive value of a completed interaction, and the risk of a data-dependent pilot allocation. None may be charged on an information set picked separately for its own convenience. I use the proved AR1K obstruction and the FW5 and FW6 finite constructions as lemmas, checking their inputs rather than re-proving them. An independent pilot calculation below gives additional sharp constants not needed for the order-level interleaving theorem.

## 1. Independent derivation: a selection-safe converse

**Experiment tested.** The delayed target index and side are independent uniform. The raw primary banks $O$ are observed from fair independent latent banks $S$ as in EQ4. The public tape $R$, calibration signs $Z^n$ and independent post-encoding frame and pilot noise obey the GX hypotheses. The encoder sees $O,Z^n,R$ with private randomness, not the latent simulation table. The endpoint errors are tested without either fresh experiment. The deployed old-service bit reader may use the genuinely interleaved record, with target error $D_{\rm dec}\le e_*-1/100$. The paid calibration and edit targets are those of SC1 or SC6. Whenever this test discusses a short horizon it is a forced-terminal test; a witness allowed to certify completion beyond its nominal lookahead is not such a test.

**First obstruction to an easy proof.** Simulating the panel by iid signs is in general not exact for the deployed bank reader. For a fair target bit $X$ and a fair independent calibration sign $Z$, a multiplicative one-time pad $M=XZ$ has no information about either alone, but $M$ times the panel product predicts $X$ at error $(1-\beta)/2$. A one-letter simulation that used only $P(Z\mid M)$ would miss this gain. This is not an asymptotic counterexample to the theorem; it identifies a false step.

**Common conditioning.** Define $C=(O,M,R,i,\text{side})$, $m=|E[Z_i\mid C]|$ and $J=E\Phi(m)$. Equivalently, condition also on $S$ and all random tables $T'$ used to generate $O$ from $S$. The posterior stays the same: given $O,R$, $(M,Z^n)$ is independent of $(S,T')$. No table shared by the encoder and simulation noise may be hidden from this accounting. Since $Z_i$ are independent fair signs independent of $O,R$,
$$
 nJ\le I(Z^n;M\mid O,R)\le H(M\mid O,R)=H(M\mid S,T',R).
$$
Thus the GX3 sensor cut and the clean four-KL cut both subtract the same $J$ and use the same original index. This is not the posterior given to the live panel controller. Giving the controller $C$ for a lower bound can only improve its decisions and the editor. It need not preserve which actions were certified at actual nodes.

**Censoring.** At a request, condition on $C$ and independent reader coins. Generate the first $d-1$ fresh signs in *visit order* as independent fair signs. The last fresh sign is their product times $B$, the single binary channel output of correlation $\beta$ from $Z_i$. This gives every adaptive reader its actual law: every strict subpanel has uniform conditional completions, and the last conditional sign has exactly the prescribed parity likelihood. Repeated probes reuse the earlier observation. Let $A$ denote actually visiting the final distinct sign; $v=\Pr(A^c)$. Its occurrence is determined before seeing $B$. If the path cap is $K\ge d$ and $L=K-d$, $A$ is measurable with respect to the old context, strict panel coins, reader coins and **the first $L$ pilots**: once pilot $L+1$ is requested before completion, completion is no longer possible. One need not condition on future pilots for this measurability argument. This distinction matters for the frame cut.

For a lower bound, on $A$ provide those $L$ pilots and $B$; on $A^c$ give all $K$ pilots but no $B$. The resulting records simulate the entire actual history on their respective events. In particular after completing the panel, the reader cannot inspect pilot $L+1$. The normalized posterior factorizes into the pilot posterior and the calibration posterior at these augmented records. The event $A$ can bias the *distribution of pilots* but does not add a likelihood factor at a fixed augmented record. The old vote and the requested polarity are known multipliers of magnitude one. If $K<d$, take just the second case.

The resulting upper bounds on conditional reliability (one minus twice paid loss) and on the squared calibration posterior without frame attenuation, after averaging $B$ on reads, are
$$
 a_0=m,\quad g_0=m^2,\qquad
 a_1=t+(m-\beta)_+,\quad
 g_1=\beta^2+\frac{(1-\beta^2)^2m^2}{1-\beta^2m^2}.
$$
Using $a_1=t$ for *all* read cases is false. An actual rule need not know $m$, and the entropy-genie posterior can be on the wrong side of its own stopping threshold. Any fruitless paid sign on $A^c$ only weakens the reliability. Define $a'=E a_{1_A}-x$, $g'=E g_{1_A}-u$; $a'\ge0$. If $b$ is the absolute sign posterior in the appropriate augmented record and $V$ is the posterior frame magnitude there, then
$$
 g'\ge E[b^2(1-V^2)+(bV-\lambda)_+^2]\ge E(b-\lambda)_+^2.
$$
The first inequality uses the feasible clipped edit and $E b^2=E g_{1_A}$. The second uses monotonicity in $V$; neither presumes a common deterministic pilot count for the two branches.

**Extension of the support and rigidity constants.** Put $s=r-r_{\rm pair}-R_c$. Both calibrated families satisfy
$$
 z=4\beta/3,\quad 3\beta/5\le t\le2\beta/3,\quad
 1/20<\chi<1/5,\quad \alpha\ge\beta,\quad R_c\le\beta^2/800.
$$
These follow from the SC6 estimates and the fixed-point logarithms in the verifier. The SC supporting price is exact at stop $z$ and read zero. The stop objective is strongly convex with slack at least $3(m-z)^2/10$. On a read with $m\le\beta$, use $g_1-\beta^2\le m^2$ and $\Phi(m)\ge m^2/2$ to bound slack by $3m^2/10$ from below. When $m\ge\beta$, the excess slack over a stop is
$$
 \alpha(\beta-t)-\chi(g_1-m^2)
 \ge \alpha(\beta-t)-\chi\beta^2\ge 2\beta^2/15=3z^2/40.
$$
Consequently even in this case the sum is at least $3m^2/80$. Write
$$
 E_0=E[1_{A^c}(m-z)^2+1_A m^2],
 \quad D_*=(z-t)^2+\beta^2-t^2.
$$
Integration jointly with both entropy cuts gives
$$
 s\ge J-R_c\ge E_0/32+\alpha a'+\chi g'.
$$
In fact, for feasible codes one has the uniform linear estimate
$$
 |v-w|\le 42\,s/\beta^2.
$$
Indeed direct expansion gives the identity
$$
 D_*(v-w)=2za'-g'
    +E[1_{A^c}(m-z)^2+1_A(g_1-\beta^2)]
    -2z E[1_A(m-\beta)_+].
$$
Here $D_*\ge\beta^2$. The positive terms sum to at most $(8/3+32)s$; the magnitudes of the two negative terms sum to at most $(20+64/3)s$, using $(m-\beta)_+\le m^2/(4\beta)$. The final correction in the identity distinguishes interleaving from ordered sound reads.

**Converse at small excess.** If $s\le10^{-5}\beta^2$ then $.00055<v<.0014$ since $w=1/1024$. Thus a completion is compulsory on positive mass, requiring $K\ge d$ and the specified $H\ge d$. In particular all policies forced to avoid the final sign obey the stronger $s\ge(1-w)\beta^2/42$. With a literal forced answer after fewer than $d$ panel signs, no first paid panel action is optimal: simulate the strict sign outcomes by coins, retain every other available action, and remove their strictly positive price. This reasoning requires that the reader is free to skip a probe or can internally implement a randomized alternative; a physical gate opened only by a paid sign would be a different model.

For the bank truncation, independently pre-generate the whole frame and pilot experiment as reader coins in the clean simulator. Replace $B$ by an independent fair sign. The total variation bill even conditionally on all the latent bank comparison variables averages to
$$
 \beta E m/2\le(\beta/2)(vz+\sqrt{32s})<.0036.
$$
This follows by the exact conditional binary TV; passing to a transcript cannot increase it. Under the true law a truncation after $L$ bank probes, answering randomly on unfinished paths, loses at most $v/2<.0007$ because all paths with more probes failed to complete. Apply TV to the *already truncated* rule. The resulting clean reader uses only its declared enlarged background, independent coins and survivor probes; the truncation does not consult the event $A$. Thus its error is below $e_*-1/400$. AR1K at that gap applies with $\min(n,\max(1,L))$ as in SC2. If $s>10^{-5}\beta^2$ this alone absorbs all bounded costs at the fixed $\beta=3/5$, but does not absorb $f_n(K)$ uniformly as $\beta\downarrow0$. In the latter case, for $s\le10^{-4}$ use the untruncated simulation at cost $\beta\sqrt{2J}/2<.001$ from $J\le R_c+s$. Otherwise the cost is absorbed by $s$. Since $f_n(K)\le f_n(L)$, these cover every depth regime; the separate sensor price follows from GX3.

On stop paths, $s\ge c E[1_{A^c}((m-z)^2+(m-\lambda)_+^2)]$ implies $s\gtrsim(z-\lambda)_+^2$ by the lower bound on $v$. For frame precision the read contribution to $g'$ is at least
$$
 E[1_A g_1(m)(1-V_L^2)]\ \ge\ \beta^2 E[1_A(1-V_L^2)].
$$
On $A^c$ with $m\le t$, the stop slack covers a constant times $\beta^2(1-V_L^2)$ regardless of actual pilot count. Since $\Pr(m>t)\le 2J/t^2<1/2$ and $m$ is independent of the full pilot path, adding the bounds gives $s\gtrsim \beta^2\Delta(L)$. Substituting $\Pr(A)\Delta(L)$ for the selective expectation directly would have been wrong. Outside the small-$s$ regime the radius and the term capped at $\delta$ cost at most constants times $\beta^2$, hence are absorbed.

**Full-range term.** Independently give every path the product $B$ and the entire $K$-pilot transcript. This is *another* lower bound, not an independence assertion about the adaptive record. Put $A_K=E V_K^2$. The two posterior factors are now independent. With $h_\lambda(y)=y^2-(y-\lambda)_+^2$, the edit requirement implies
$$
 u\le h_\lambda\left(\sqrt{A_K E g_1(m)}\right)
 \le h_\lambda\left(\sqrt{A_K(\beta^2+2J)}\right)
$$
by concavity in the squared argument and $g_1\le\beta^2+m^2$. Thus $a_K=h_\lambda^{-1}(u)/\sqrt{A_K}$ satisfies $s\ge(a_K^2-\beta^2)/2-R_c\ge(a_K^2-z^2)/2$. Exact feasibility requires $E h_\lambda(V_K)\ge u$ and $\vartheta\le q$ even after revealing all calibration and raw observations. Conversely, under the symmetric invariant sensor and realizable disk hypotheses, exact storage of the two hard words and all calibration signs with no panel access and $K$ pilots achieves these endpoint inequalities. The perfect-frame test cannot replace the exact $E h_\lambda(V_K)$ test. The AR and sensor cuts and the geometrical prices are summed only after reducing by a fixed comparison constant. The inverse is used only in feasible cases, excluding zero radius or zero available frame information.


## 2. Independent construction and what the comparison tests

Write $u_0=\sin(\pi/M)$ for a finite group, and $y=L\Gamma u_0^2$. If $y$ is bounded, the two GX2a orders give $\Delta(\lceil L/2\rceil)\lesssim\Delta(L)$ uniformly on that interval, including a change of regime; for a circle the same comparison holds for all $L\Gamma$. For large $y$, inspect $P=\lceil3L/4\rceil$ pilots first. Set $S=P\Gamma$ and use the rotation-invariant test whether the normalized sum $U$ is within $\sqrt S u_0/4$ of *some* noiseless root. This event is observable, unlike a test on the true pilot noise. Its complementary probability is at most $\exp(-3y/64)$. At any passing observation the nearby root is unique; every competitor at chord $2v_j=2\sin(j\pi/M)$ has likelihood ratio against that nearby root bounded by
$$
 \exp(-4Sv_j^2+S v_j u_0)\le\exp(-3S v_j^2).
$$
By comparing to the nearby root rather than a plug-in truth, the posterior variance is at most $8\sum_{j\ge1}v_j^2 e^{-3S v_j^2}$ with $j\le M/2$. Since $2j/\pi\le v_j/u_0\le j$, this is $O(u_0^2e^{-9y/4})=O(\Delta(L))$ uniformly. On failure continue to $L$ pilots: the *unconditional* loss from this branch is at most $\Delta(L)$ by nonnegativity on the pre-sampled full experiment. No conditional estimate by $\Delta(L)$ is needed.

The bank code has depth $\lfloor L/4\rfloor$ (or a half split in the bounded regime), with decoded error at most $q$ on early release and fair guessing otherwise. Use independent bank and calibration subarchives. Conditional on the pilot test the bank law is unchanged, so deployment loses at most $\Pr(\text{late})/2$. This is why the positive margin $e_*-.01-q$ must stay bounded away from zero. Specifically $q\le b+.01$ leaves a margin greater than $.0208$ by AR1, and $y\ge128$ gives $\Pr(\text{late})<.01$. The claim is **not** a uniform proof for $D_{\rm dec}\le b+\tau$ with $\tau=0$. The endpoints continue to be met by the original bank code without panels or pilots. For small bounded positive depth the code storing the entire hard bank is allowed, as a constant cost is absorbed by $f_n(L)$ there.

With clipped radius $\lambda\ge\beta$, stop at $z$ on a fraction
$$
 w'=w+\frac{C z^2\Delta(L)+(z-\lambda)_+^2}{z^2-\beta^2}
$$
for the constant $C$ in the pilot bound, and use read at zero on the rest. This is at most one once $C\Delta(L)\le1/64$. Independent pilot decisions are selected before the panel, so the average edit loss at either intended terminal magnitude is bounded by its ideal cost plus the numerator of the fraction. Rounding the stop fraction and bias up only improves the two constraints, because the clipped gain increases with the sign magnitude and $z>\beta>t$. All stops use balanced shells of length at least $wn$, bounded away from the mismatch endpoints. This remains true when $\beta$ falls faster than $1/n$. The rate surcharge is $O(\beta^2\Delta(L)+(z-\lambda)_+^2+f_n(L))$ and the true conditional sign prices are the FW2 prices.

Otherwise the minimum term or the radius term already controls $\beta^2$ up to a fixed factor (or the sensor or depth surcharge is bounded away from zero). For $\beta=3/5$ this pays for the exact feasibility code. For the vanishing regime, $a_K^2\le z^2+(a_K^2-z^2)_+$ is now affordable. If $a_K>3/20$ use exact storage. Else use the half-split, balanced one-sided stop bias $6a_K\le9/10$, no panel, and the SC7 pilot lower mean $E V_{\lceil K/2\rceil}\ge\sqrt{A_K}/6$. Convexity of $h_\lambda$ yields the edit guarantee at cost $O(a_K^2+\ln(en)/n)$. The needed lower mean follows by testing the sign of the real part and the moment bounds in SC7; it does not rely on positive noise being small.

**Ordering comparison.** For $G=C_2$, $n=L\to\infty$, $\Gamma=\ln L/L$ and fixed admissible $d$, take a clean primary channel, full radius and fixed panel strength. With $s=\ln L$, $\Delta(L)\asymp 1/(L\sqrt s)$, so the free law costs order $s/L$. The ordered sum at $j=\lfloor L\ln s/s\rfloor$ costs $O(s^2/(L\ln s))$. At any $j\le3L\ln s/s$ the primary term alone costs at least this order. At any larger $j$ monotonicity and GX2a give frame cost at least order $s^{5/2}/L$. Thus the ratio grows as $s/\ln s$. This is a difference of *excess label rates* above their common ideal intercept; the uncentered rate ratio does not diverge. The comparison uses the same independent raw sensor and noises and the same total cap. Its advantage is the right to reserve resources conditionally before freezing the deployed vote, not knowledge of the future frame at encoding.


## 3. A sharp early-release law for the pilot experiment

This additional result explains why early release can preserve the *full* pilot accuracy for discrete frames. It quantifies the threshold rather than optimizing a generic constant in the interleaved order bound. It is not needed as a premise for §§1–2.

### Exact two-time reduction

Use the GX1 pilot experiment and squared frame loss alone. Let $P,L$ be integers with $0\le P\le L$ and let $p\in(0,1/2)$ be fixed. Optimize over all adapted stopping times $N\le L$ with $\Pr(N\le P)\ge1-p$ and all reports, with independent random coins allowed. Other experiments independent of the frame and **all** the pilot noises are harmless additional coins, including when adaptively interleaved. Write $\mathcal F_j$ for pilot data to time $j$, $R_j=1-|E(g\mid\mathcal F_j)|^2$, $\Delta(j)=E R_j$. For an integrable random variable $D$ define the lower partial expectation
$$
 \mathfrak T_q(D)=\inf_{0\le b\le1,\ E b=q} E[bD],\qquad 0\le q\le1.
$$
This is the integral of the lower $q$ quantiles, not their conditional mean. One can always take $b=1$ below a threshold and $0$ above, splitting its atom to get mass $q$: subtract the threshold in the integrand to prove optimality. It follows also that $|\mathfrak T_q(X)-\mathfrak T_q(Y)|\le E|X-Y|$ on any coupling, since optimizing over that common space gives the same answer.

The optimal squared loss is exactly
$$
 \mathcal R(P,L,p)=
 \Delta(L)+\mathfrak T_{1-p}\big(R_P-E[R_L\mid\mathcal F_P]\big).
$$
Indeed one may defer each early stop to $P$ and each late stop to $L$, using the posterior report. The event of early release is measurable by $P$, allowing coins. The conditional improvement is nonnegative by the squared projection identity, so equality in the probability constraint is harmless. Conversely the threshold rule implements this optimum. The rule is invariant and the posterior report equivariant; by invariance the same answer holds if the risk and probability requirements are worst-frame rather than Haar-averaged.

### Discrete, well-resolved case: threshold and constants

For $C_M$ write $u=\sin(\pi/M)$, $c=\cos(\pi/M)$, $s_j=j\Gamma$, $x_j=s_j u^2$, and $r_M=1$ for $M=2$, $r_M=2$ for $M\ge3$. For independent real variables $X,Y$ of density $\varphi(y)=e^{-y^2}/\sqrt\pi$, let $z_{M,p}$ be the $p$-quantile of
$$
 Z=uX-c|Y|.
$$
Its density is $f_M(z)=2\varphi(z)\int_{cz/u}^\infty\varphi(v)\,dv$. This follows by rotating $(X,Y)$ on $Y\ge0$ and using reflection. In particular $\varphi(z)\le f_M(z)\le2\varphi(z)$ on $z\le0$. The quantile lies in a compact subinterval of $(-\infty,0)$ depending only on $p$; for the upper endpoint compare $Z$ with $uX-cY$ under the same coupling. On that compact interval, slightly enlarged inside $(-\infty,0)$, the densities are uniformly bounded below and uniformly Lipschitz, since $(c/u)\exp[-(cz/u)^2]$ is bounded.

As $x_P\to\infty$ one has, **uniformly in $M\ge2$, $L\ge P$ and $\Gamma>0$**,
$$
 \Delta(L)\sim \frac{r_M\sqrt\pi}{2}\,u^2 \frac{e^{-x_L}}{\sqrt{x_L}},
 \qquad
 \mathcal R(P,L,p)\sim
 \Delta(L)+ u^2 f_M(z_{M,p})
 \frac{\exp(-4x_P-4\sqrt{x_P}z_{M,p})}{\sqrt{x_P}} .
$$
Here a ratio equivalent applies to the whole sum; it does not assert equivalence of its difference from $\Delta(L)$ if the second term is negligible. In particular $\mathcal R=O_p(\Delta(L))$ holds **if and only if**
$$
 4x_P+4\sqrt{x_P}z_{M,p}\ge x_L-O_p(1).
$$
This places the critical fractional pilot expenditure at $1/4-z_{M,p}/(2\sqrt{x_L})+O_p(1/x_L)$ in the continuous energy coordinate. If $a=4x_P+4\sqrt{x_P}z_{M,p}-x_L$ stays bounded, the ratio is
$$
 \frac{\mathcal R}{\Delta(L)}
 =1+\frac{4 f_M(z_{M,p})}{r_M\sqrt\pi}e^{-a}+o(1).
$$
All integer choices are tested by the original energy inequality, not by rounding a fractional expansion with an unpriced error. The necessity concerns the pilot-only service with a prescribed early-release probability; it does not assert that a particular fraction of the path budget is necessary in every architecture.

**Proof of the full-pilot equivalent.** Use a single normalized pilot at energy $s$ and $x=su^2$. For center $a_i=\sqrt s\,g_i$, write $p_i$ for the translated Gaussian density. Posterior variance gives the pair formula
$$
 \Delta=\frac1M\sum_{i<j}|g_i-g_j|^2
      \int\frac{p_i p_j}{\sum_k p_k}.
$$
For an adjacent pair at half-distance $\sqrt x$, the same integral with denominator $p_i+p_j$ is
$$
 \frac{e^{-x}}{2\sqrt\pi}\int_{\mathbb R} e^{-t^2}\operatorname{sech}(2\sqrt x\,t)\,dt
 \ \sim\ \frac{\sqrt\pi}{4\sqrt x}\,e^{-x}
$$
by centering on the midpoint, integrating the orthogonal coordinate, and using $\int_{\mathbb R}\operatorname{sech}(v)\,dv=\pi$ (substitute $e^v$). The full denominator changes this by a relative $o(1)$ uniformly. In fact inside the ball of radius $\sqrt x/10$ about the midpoint $a$, any third center at circular index distance $j$ from the first center satisfies
$$
 |a_k-a|^2=
 \tfrac12(|a_k-a_i|^2+|a_k-a_{i+1}|^2)-x
 \ge x\left(1+2(v_j/u)^2\right),\qquad v_j=\sin(j\pi/M).
$$
For $r=v_j/u\ge1$ the competing exponent exceeds the first-pair exponent by at least
$x[(\sqrt{1+2r^2}-1/10)^2-(11/10)^2]\ge x r^2$.
Since $2j/\pi\le r\le j$ and there are at most two such roots per index distance, their total relative likelihood is $o(1)$. Outside the ball the numerator divided by $p_i+p_j$ is bounded by $\sqrt{p_i p_j}/2$, so its discarded mass is at most $e^{-x-x/100}/2$. Finally all nonadjacent pairs cost only $O(u^2\sum_{j\ge2}j^2e^{-4xj^2/\pi^2})$ using the same square-root bound. This is negligible relative to the nearest terms. There are $Mr_M/2$ unordered adjacent pairs, giving the claimed constant.


**Proof of the screened prefix equivalent.** Put $x=x_P$ and work in coordinates relative to the true root, so the observation noise is $X+iY$. On $|X+iY|\le\sqrt x/10$, the nearest competitor has relative likelihood
$$
 T=\exp(-4x-4\sqrt x\, Z).
$$
For $M\ge3$ the other adjacent competitor has likelihood $T e^{-8\sqrt x c|Y|}$, and for $M=2$ there is no second one. All competitors with $j\ge2$ have likelihood at most $\exp[-x(4r^2-.4 r)]$, $r=v_j/u\ge2j/\pi$. Even after multiplication by $r^2$ their sum is $O(Te^{-c_0 x})$ for an absolute $c_0>0$, since $T\ge e^{-4.4x}$ and $4(4/\pi)^2-.4(4/\pi)>5$. The posterior variance is its second moment about the true root minus its squared posterior displacement. The latter is at most the total posterior mass off that root times the second moment, by Cauchy–Schwarz. This yields
$$
 R_P=4u^2T\left(1+\mathbf 1_{\{M\ge3\}} e^{-8\sqrt x c|Y|}
                          +O(e^{-c_0' x})\right)
$$
uniformly on this good event for some $c_0'>0$. The exceptional probability is $e^{-x/100}$.

To justify quantile selection rather than thresholding on the unobservable $Z$, define the **observable**
$$
 D_x=\frac{-\ln(R_P/(4u^2))-4x}{4\sqrt x}.
$$
On the good event $|D_x-Z|\le C/\sqrt x$. Moreover, uniformly over the compact negative interval around $z_{M,p}$,
$$
 \sup_a|\Pr(D_x\le a)-\Pr(Z\le a)|=o(x^{-1/2}).
$$
For $M=2$ the approximation error on the good event is exponentially small. For $M\ge3$, when $|Y|>x^{-1/4}$ the error is exponentially small in $x^{1/4}$ since $c\ge1/2$. The remaining possible differences require both $|Y|\le x^{-1/4}$ and $|Z-a|\le C/\sqrt x$. Their joint density is bounded there uniformly: it is at most $(\pi u)^{-1} e^{-(Z+c|Y|)^2/u^2}$, and the numerator in the exponent stays separated from zero. The probability is therefore $O(x^{-3/4})$. This proves the assertion without replacing an observable threshold by an oracle one.

Select the largest $1-p$ mass of $D_x$ (with ties split), which is the lowest $1-p$ of $R_P$. The cutoff is $z_{M,p}+o(x^{-1/2})$. On the interval from the cutoff to a fixed slightly larger negative point, replacing the distribution function of $D_x$ by that of $Z$ in the integral of $e^{-4\sqrt x(D_x-z_{M,p})}$ costs $o(x^{-1/2})$: integrate by parts, using the bounded variation of the integrand there. Cutoff atoms have mass $o(x^{-1/2})$ by the same distribution-function estimate. Shifting the cutoff back to $z_{M,p}$ costs that same order. The remaining upper tail costs exponentially little in $\sqrt x$. Integrating the uniformly Lipschitz density from $z_{M,p}$ upwards now gives $f_M(z_{M,p})/(4\sqrt x)+o(x^{-1/2})$. Thus
$$
 B_P:=\mathfrak T_{1-p}(R_P)
 \sim u^2 f_M(z_{M,p})
            e^{-4x-4\sqrt x z_{M,p}}/\sqrt x.
$$
Exceptional observations could not have been dropped by multiplying their probability by a trivial unit loss; the cutoff argument is essential when $u$ itself vanishes rapidly.

**Why the two costs add asymptotically.** A policy using the prefix test just constructed has loss at most $\Delta(L)+B_P$. If $x_P\ge x_L/3$, $B_P=o(\Delta(L))$ by the two equivalents, so the lower bound $\Delta(L)$ suffices. Otherwise $t=x_L-x_P\ge2x_L/3$. Conditional on the prefix, let $\pi_i$ be the frame probabilities and $b=1-\max_i\pi_i$. Then $R_P\ge2u^2 b$ by the pair formula. Applying the pair formula to the future experiment with prior $\pi$ and using the arithmetic-geometric mean bound in each denominator gives
$$
 E[R_L\mid\mathcal F_P]\le
 \tfrac12\sum_{i<j}|g_i-g_j|^2\sqrt{\pi_i\pi_j}
                      e^{-t\,|g_i-g_j|^2/(4u^2)}
 \le C u e^{-t}\sqrt{R_P}.
$$
For the last inequality, at each displacement $j\ne0$ modulo $M$ one has $\sum_i\sqrt{\pi_i\pi_{i+j}}\le2\sqrt b+b$: remove the two pairs involving a largest atom and apply Cauchy–Schwarz to the rest. The remaining geometric sum is $O(u^2 e^{-t})$ as in the full-energy comparison.

For an optimizing early event $D$ one has $B_P\le E[R_P1_D]\le\Delta(L)+B_P$. Hence, by Cauchy–Schwarz, the subtracted late risk on that event is at most $C u e^{-t}\sqrt{\Delta(L)+B_P}=o(\Delta(L)+B_P)$ by the full-pilot lower equivalent and $t\ge2x_L/3$. This proves the equivalent of the sum. Finally divide $B_P$ by $\Delta(L)$. A bounded ratio forces $4x_P+4\sqrt{x_P}z_{M,p}\ge x_L-O_p(1)$; conversely this inequality forces $x_P$ comparable with $x_L$ and suffices. Expanding the positive quadratic root proves the transition and ratio formulas.


### Circle and unresolved angular cells: the lattice crossover

Here is the complementary high-energy law. Suppose $s_P=P\Gamma\to\infty$, $x_P\to a\in[0,\infty)$ and $P/L\to\rho\in[0,1]$. For the circle use $x_j=0$. For $a>0$ let
$$
 w_j^{(a)}(y)=
 \frac{\exp[-(y-2\sqrt a\,j)^2]}{\sum_{k\in\mathbb Z}\exp[-(y-2\sqrt a\,k)^2]},
 \qquad
 D_a(y)=\operatorname{Var}_{w^{(a)}(y)}(2\sqrt a\,j),\qquad
 d_a=E D_a(Y).
$$
Take $D_0(y)=d_0=1/2$. Here $Y,Y'$ independently have density $\varphi$. Define $B_{a,0}=0$, $B_{0,\rho}=\rho/2$, and for $a,\rho>0$ put
$$
 B_{a,\rho}(y)=
 \rho\sum_{j\in\mathbb Z} w_j^{(a)}(y)
 E_{Y'}D_{a/\rho}
 \left(\sqrt{\rho}(y-2\sqrt a\,j)+\sqrt{1-\rho}\,Y'\right).
$$
Then
$$
 s_P\Delta(P)\to d_a,\qquad
 s_P\mathcal R(P,L,p)\longrightarrow
 E B_{a,\rho}(Y)+\mathfrak T_{1-p}(D_a(Y)-B_{a,\rho}(Y)).
$$
For a circle or $a=0$ the second limit reduces to $(1-p+p\rho)/2$. Thus a nonvanishing fraction of early releases on a circle cannot preserve the full leading constant when $P/L$ stays below one. The conditional mixture over $j$ in $B_{a,\rho}$ is important: the realized noise in a frame oriented to the unknown truth is not an observable pilot statistic.

**Proof.** Consider first any single energy $s\to\infty$ with $x=s\sin^2(\pi/M)\to a<\infty$. Conditional on the true frame, rotate it to one and use $U=\sqrt s+X+iY$. Then $s R$ is exactly the posterior variance in the complex plane of $d_j=\sqrt s(e^{2\pi i j/M}-1)$ under weights proportional to $\exp(-|X+iY-d_j|^2)$, with indices centered on zero. For fixed $j$, $d_j\to 2i\sqrt a\,j$, and for $a>0$ the uniform lower bound $|d_j|\ge(4/\pi)\sqrt x |j|$ and the upper bound $|d_j|\le2\sqrt x |j|$ dominate the weight sums through second moments on compact sets of $(X,Y)$. Thus $sR\to D_a(Y)$ locally uniformly. If $a=0$, multiply all sums by mesh $2\pi\sqrt s/M$. With $t=2\pi\sqrt s\,j/M$, $d_j\to it$ locally uniformly in $t$, and $2|t|/\pi\le |d_j|\le |t|$. Gaussian domination of tails makes these Riemann sums converge to the variance of the continuous normal kernel proportional to $\exp[-(y-t)^2]$, namely $1/2$. For the circle use the same integral with $t=\sqrt s\,\theta$ directly. All the convergences hold in mean as well, since by comparison to the estimator $U/\sqrt s$ and conditional Jensen,
$$
 E[(sR)^2]\le E|X+iY|^4=2.
$$
In particular the formulas apply to both the prefix and the final experiment. The functions $D_a$ for $a>0$ are continuous, bounded and periodic, by the same local convergence of the defining sums and by translating the index.

For $\rho=0$ the $s_P$-scaled future risk tends to zero in mean since $s_L\Delta(L)\le1$. For $a=0,\rho>0$ the scaled future risk tends to $\rho/2$ in mean, hence so does its conditional expectation. For $a,\rho>0$, condition on the prefix and average over possible true orientations indexed by $j$ relative to the actual orientation in the foregoing coupling. For candidate $j$ the normalized prefix noise in its own coordinates is
$$
 e^{-2\pi i j/M}(X+iY-d_j).
$$
The future normalized noise at time $L$ is this vector times $\sqrt{P/L}$ plus a fresh Gaussian times $\sqrt{1-P/L}$. Replace $s_L R_L$ by $D_{a/\rho}$ of the final imaginary noise, first in the actual-truth coupling. This replacement has vanishing mean error, hence also after conditioning on the prefix. Its conditional expectation is the mixture over candidates just described. The prefix posterior weights converge to $w_j^{(a)}(Y)$ with summable tails for each fixed prefix noise, and $D_{a/\rho}$ is bounded and continuous. Thus $s_P E[R_L\mid\mathcal F_P]$ converges to $B_{a,\rho}(Y)$ in mean in this coupling. The Lipschitz property of $\mathfrak T_q$ and the exact two-time reduction prove the result. No assertion here uses Gaussian tails in an arbitrary non-Gaussian sensor.


### Two finite pilot certificates

**A nonasymptotic early-screen interval.** Take $M=2,\Gamma=1,P=36,L=120$. At the prefix release on $|\operatorname{Re} U_P|\ge5$ and let $p$ be the resulting late probability. Then
$$
 .0786496035251<p<.0786496035252,\qquad
 1.4645395<\mathcal R(P,L,p)/\Delta(L)<1.46894695 .
$$
These bounds refer to the **optimal constrained risk**, not a numerical simulation. For $C_2$ the posterior magnitude is $|\tanh(2\sqrt P\,\operatorname{Re}U_P)|$, so this event indeed minimizes the early *component* and $p=\Pr(-11<X<-1)$. The full risk is between
$$
 e^{-L}\frac{\pi-2/L}{2\sqrt{\pi L}}
 \quad\text{and}\quad
 e^{-L}\frac{\pi}{2\sqrt{\pi L}}
$$
by the exact two-root integral, $e^{-v^2/(4L)}\ge1-v^2/(4L)$ and $\int v^2\operatorname{sech}(v)\,dv\le8$ over the real line. At the prefix,
$$
 B_P=\frac{2e^{-P}}{\sqrt\pi}\int_5^\infty e^{-v^2}\operatorname{sech}(2\sqrt P\,v)\,dv
 \in [1-e^{-120},1]\cdot\frac4{\sqrt\pi}\int_{11}^\infty e^{-v^2}\,dv .
$$
The interval follows by factoring the larger exponential out of the hyperbolic cosine. Bound $\int_b^\infty e^{-v^2}dv$ between $e^{-b^2}/(2b+1/b)$ and $e^{-b^2}/(2b)$ by one integration by parts. For the optimum, at each prefix the future pair bound in the proof above reduces to $E[R_L\mid\mathcal F_P]\le e^{-(L-P)}\sqrt{R_P}$. For any candidate early contribution $B\ge B_P$, total risk is therefore at least $\Delta(L)+B-e^{-(L-P)}\sqrt B$. The latter increases over this range, since $B_P>e^{-2(L-P)}/4$ by the given lower bound. The constructive upper bound is $\Delta(L)+B_P$. Cancel the common $e^{-120}$ before arithmetic. The code uses the alternating Gaussian integral up to one, integer square-root bracketing, a Machin identity with alternating arctangents, and alternating Taylor intervals reduced to $[0,1]$ with outward squaring. The tail estimates just proved control the residuals.

**A resolved value of the crossover constant.** For $a>0$, the lattice quantity $d_a$ equals $E\operatorname{Var}(Y\mid Y\bmod 2\sqrt a)$: at a given residue $y$, the alternatives $y-2\sqrt a\,j$ have the weights in the formula. In particular $0<d_a<1/2$. The upper bound is strict, for $E[Y\sin(\pi Y/\sqrt a)]\ne0$ by differentiating the Gaussian characteristic function. To see that transform directly, integrate by parts with $\varphi'=-2y\varphi$. The function $F(t)=E e^{itY}$ satisfies $F'=-(t/2)F$, $F(0)=1$.

At $a=1$ the certificate gives
$$
 .464256057069581487316 < d_1 < .464256057069581487317.
$$
On $[-1,1)$ the residue density is $\rho(y)=\tfrac12 Q(\pi y)$,
$$
 Q(t)=1+\sum_{k\ne0}q^{k^2}e^{ikt},\qquad q=e^{-\pi^2/4}.
$$
Indeed periodize $\varphi$ and integrate against each complex exponential to obtain these coefficients. This series converges absolutely with all derivatives. Equality follows also without appealing to a Fourier inversion assumption: a continuous periodic difference with zero coefficients has zero convolution with each kernel $N^{-1}|\sum_{j=0}^{N-1}e^{ijt}|^2$. Their average is one and they are $O(1/N)$ outside any neighborhood of zero mod $2\pi$ by the geometric series, so convolution converges uniformly to the difference. Now $E[Y\mid y]=-\rho'(y)/(2\rho(y))$ by termwise differentiation of the Gaussian sum. Taking its mean square gives
$$
 d_1=\tfrac12-\tfrac{\pi^2}{4}\,[e^{0it}]\,(Q'(t)^2/Q(t)).
$$
Here the brackets mean the constant Fourier coefficient. Put $A=Q-1$. Retain frequencies through four and round each positive coefficient with error at most $2\cdot10^{-25}$. Both $A$ and $A'$ have absolute coefficient sum below $1/5$, and both rounding-plus-tail errors are below $\epsilon=40\cdot10^{-25}+20(.09)^{25}<10^{-23}$ since $q<.09$ and the omitted derivative terms have ratios below $1/2$. The same absolute bounds hold for the approximations. Thus replacing the numerator and denominator in $Q'^2/Q$ costs at most
$$
 \left(\frac{2/5}{4/5}+\frac{1/25}{(4/5)^2}\right)\epsilon
 \le\epsilon .
$$
Discarding terms of degree at least 30 in the geometric reciprocal in $A$ costs at most $1/(20\cdot5^{30})$ after multiplication by the numerator. The code computes the remaining constant coefficient by exact Laurent-polynomial convolution. This is a finite enclosure of the analytic limit constant; the convergence to that constant was proved separately.

## 4. Disposition on the actual draft

**Accept FI1–FI5, including the SC7 extension on their stated input classes.** I inspected the assembled stage texts, not just the initial informal argument. File versions reviewed:

* `M3d_interleaved.md`: SHA-256 `1aea22927831e15fac084e7e14089c62c70062c0a3371e89baab88dd8bfb331c`.
* `M3c_shared.md`: SHA-256 `1ca7c2eefbf31723bcab95e1b760efa16eda3699fb60466e15d20bd8696964f9`.

No blocking discrepancy remains in those versions. In particular:

* The deployment reserve is explicitly fixed. This is essential for the FI4 bank fallback; the earlier, broader FW references alone would not have supplied it. The threshold $q<e_*-.01-.025$ holds throughout the displayed range by AR1.
* The frame factorization in FI2 uses a path indicator fixed by the observed transcript, not the law of an externally chosen stopping time. My augmented-record alternative proves the same inequality while avoiding any assertion that the realized early event is independent of frame confidence. Conditioning on the final count before averaging the informative parity would be invalid, and the draft explicitly avoids doing that.
* For $\beta\le.01$ the draft's untruncated TV bound $.005$ leaves enough gap for AR1K; for $\beta>.01$, $s\ge10^{-5}\beta^2$ implies $s>10^{-9}$ and suffices to absorb the bounded term $f_n(K)$. This is a valid alternative to §1's division by the two contact families.
* FI3's observed-root criterion, clipping law, nested application of SC7's no-panel construction and FI5's monotone cutoff all check. In SC7 the pilot lower-mean proof uses $E(\operatorname{Re}g)^2\ge1/2$, including $M=2$. In the weak-pilot or tiny-radius cases the extra term involving $a_K$ cannot be silently discarded.
* Editorial only: in FI4, “the required additional rate is bounded below” refers to a fixed lower bound on the **right-hand scale** in FI1. This is the direction needed for the existence proof. In FI2, $E(b')^2$ denotes $E[(b')^2]$, as established by the next display. The feasibility converse without symmetry is necessary only; attainment presupposes the same hypotheses as SC7.

The optional §3 develops a separate stronger pilot-only result. It is not being counted as a second independent review of itself.

**Independent replay:** `python -B -s -S -X utf8 repro/check_review_interleaving.py`. This uses neither the author's arithmetic library nor external data. It checked 842 support comparisons and contact identities; 32 noisy-table contexts; 8,192 joint hidden and observation paths with 608 reached leaves, including strict pilot censoring and a bank read exceeding the post-panel cap; 36 exact constrained pilot Bellman problems; finite pilot precision at the $C_2$ transition; and the nontrivial lattice constant above. The finite interleaving example uses binary sign pilots and deliberately does not assume the policy is sound. The Gaussian conclusions use separate analytic enclosures. These calculations are stress tests and finite bounds, not proofs by extrapolation.

