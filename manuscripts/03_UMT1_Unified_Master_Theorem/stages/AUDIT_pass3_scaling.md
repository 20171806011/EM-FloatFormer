# Pass 3: radius, joint scaling and the greedy comparison

**Disposition: accept SC5, SC6 and BK5b–d as stated, with the qualifications below.** I found no blocking algebraic or quantifier error. I checked the stage files first, then compared the relevant earlier audits. I used the stated AR1K as a lemma, checked its inputs here, and did not re-prove the entire archive chapter. This is an internal mathematical review. The two extensions below are additional arguments, not premises needed to rescue the statements.

## 1. SC5: the radius diagram

* The menu must allow **all** stop biases, even $m<t$, since capacity can be withheld. For feasible codes $a'=E a_f-x\ge0$ and $g'=E b_f^2-u\ge0$ even for a clipped or noisy frame, because the achieved gain cannot exceed $E b_f^2$. On stops $2z(m-t)-(m^2-\beta^2)+(m-z)^2=(z-t)^2+\beta^2-t^2$; on reads the correction in $E_0$ cancels the excess second moment. This proves the displayed rigidity identity. The stop and read slack estimates and SC2b control $E_0$, not merely the signed difference of two possibly large errors.
* I get $C=1/2560$, $u=9223/25600$ and $A_z=7/10$. For $\beta\le\lambda\le z$ the secant equation is $(2\lambda-A_z)m=\lambda^2+\beta^2-A_z t$. The denominator stays at least $1/2$. The claimed $[z,22/25]$ interval and stop weights follow. The numerator of $\chi_\lambda$ increases with $m$ and is less than $6/25$ even at $m=22/25$; its denominator is at least $6/25$. For $\alpha_\lambda$ the two sides of the strict comparison in SC5 are respectively above $1.08$ and below $.98$. On $[0,\lambda]$ it is the **derivative** of the stop objective that is strictly convex, not necessarily the objective. Its endpoint signs and the increasing derivative above $\lambda$ are sufficient. On reads the uncut second moment bounds the gain and is attained at zero; $\kappa<1/2$. The claimed contacts thus support the full menu.
* For the expansion, $(z-t)(2z-A_z)=(z-t)^2+\beta^2-t^2$. Differentiating $C\Phi(m)/(m-t)$ once at $z$ and multiplying by $1/(2z-A_z)$ yields exactly $w\chi$, in the printed interval. This is an ideal-frame coefficient, not a finite-depth or joint-SNR coefficient.
* At $\lambda\le\beta$ the larger read posterior is at least $\beta$. The smaller, $(\beta-b)/(1-\beta b)$, has weight $(1-\beta b)/2$. Only this leaf can contribute the positive-part bonus, giving SC5's formula. Dividing by $b^2$ makes the numerator nondecreasing and denominator nonincreasing on the positive branch. The shortcut “no bonus” fails already at $b=t,\lambda=\beta$.
* The tangent root is in $(.927561975482,.927561975483)$. Thus $D_\beta<D_c<C<m_\beta-\beta<1-\beta$ and the first fraction has a strictly positive denominator. The price bound $\chi'k_\lambda<1/2$ follows from $k_\beta\Phi'(m_\beta)<\beta$ and monotonicity of $k_\lambda/\lambda$. At $\alpha'=0$ the stop derivative is zero at the origin, strictly negative inside $(0,\lambda]$ and up to contact. This still gives the global minimum. In the all-stop range the line at a fixed read gain $H$ has derivative $\Phi''(m)[H-h_\lambda(m)]/(2\lambda)<0$ as the contact moves right. This calculation, rather than extrapolating a bounded price all the way to one, proves the last branch. Both neighboring formulas agree at each common endpoint.
* At $D_\lambda=1-\beta$ only an exact stop works. This is equivalent to $\lambda=1-\sqrt{1-u}$ in the radius range. A finite positive-noise pilot experiment has $V<1$ almost surely, so no exact equality there is feasible even with perfect labels. **Editorial guard:** “known frame” means an actually revealed frame, not the limit of feasible optima with fixed endpoint demand and each pilot count finite. The last sentence of SC5 already guards this distinction.

Achievability is for limiting rate. The exposed stop atoms satisfy $m>\beta>t$ and replacing a zero-bias read by such a stop improves both requirements, since $h_\lambda$ is increasing. Rounding weights and stop biases upwards therefore works, including near a segment boundary; no positive edit slack need be manufactured at the exact-record endpoint.

## 2. SC6 and its interfaces

**Information accounting.** The label term $J$ must refer to the actual pre-panel posterior after conditioning on the chosen cap and any visible tie coin. FW4b applies both to raw words with public randomness and separately to clean words with the independent simulation table. Neither step permits changing that posterior to one conditioned on the table. GX3's sensor argument uses the actual mutual information of the label, not its cardinality twice. For the AR1K argument the enlarged tape, residual words and conditional centers stay fixed through truncation; a reader at depth zero can ignore a dummy probe and depth above $n$ is simulated by the whole survivor. The truncation event is decided at the primary stage. If the event has probability less than $3\gamma/2$, an independent fair fallback loses at most $3\gamma/4$, leaving gap $\gamma/4$ in the same reference neighborhood. No panel or frame information has leaked into that step.

**Uniform lower bound.** The denominator in the contact price is $(53/45)\beta^2$. The two rational numerator bounds in SC6 do give $1/20<\chi<1/10$ and $\alpha>\beta$. The tangent root lies strictly between $\beta$ and $z$; its expansion follows by dividing the root equation by a quantity of order $\beta$, not by a fixed nonzero number. The leading ratio is $w(4/3-6/5)^2=4w/225$. This compares with an **unrestricted** protected-only baseline; the positive ideal increment at full radius should not be read as a formula at $H<d$.

The charge $s\gtrsim\vartheta+f_n(K)$ is available before any depth quantile is selected. For the small-$s$ case, $9/5000-w(200/221)>1/1200$ is strict. Since a read contributes reliability $t$, $E[1_{A^c}m]\ge w(z-t)$ and $E m^2\le2J<2\beta^2$. The resulting positive constant lower bound on stop probability is essential for a uniform radius estimate. The quantile exists once the stop probability is below $\gamma$. On every read, including the least favorable sign and a root tie, $b_f\ge2\beta/5$. The hypothetical full remaining pilot record is legitimate by independence and ordering; adaptive early termination can only lose. This prices $f_n(j)$ and $\delta\Delta(K-d-j)$ at one and the same integer. Combining valid lower bounds by a fixed fraction of their sum is legitimate; charging the full available excess separately to both would not be.

An additional uniform check on rigidity: the SC5 identity with the SC6 parameters gives
$$
 -\frac{900}{53}\frac{s}{\beta^2}\ \le\ v-w
 \le\frac{120}{53}\frac{s}{\beta^2}.
$$
Indeed $\alpha a'+\chi g'+(2/5)E_0\le s$, so $g'\le20s$ and $2za'+E_0\le(8/3)s$. A uniform $O(s)$ assertion without the $\beta^{-2}$ scale would not follow.

**Uniform upper bound.** In the cheap panel branch both $f_n(j)\le\delta/64$ and $\Delta(P)\le1/64$ hold. The worst stop-mass increment is $(16/9\cdot1/64+1/9)/(7/9)=5/28$. The compensation is an **average** over the pilot record; a pointwise bound on $1-V^2$ by $\Delta(P)$ is neither valid nor needed. In the other branch the guarantee is $(13/9)\beta^2>u$ and $\min(\delta,\mathcal B_n^\delta)\ge\delta/64$. With zero assigned panel capacity the literal stop is sound even if $H=0$.

For the shell step, take the small constant $\eta$ to force $n$ above the balancing cutoff divided by $w$ (use $f_n(K)\ge\ln(en)/n$). With $l\ge nw$ and $j_{\rm sh}=\lfloor l(1-z)/2\rfloor-1$ the ideal mismatch has margin at least $1/l$ below $(1-z)/2$, larger than $10/l^2$ for large $l$. This handles even a bias going to zero faster than the shell grid. Both $j_{\rm sh}/l$ and $1-j_{\rm sh}/l$ stay uniformly positive. The unencoded read coordinates have exactly zero prior bias because the bank transcript uses the independent bank code alone. For a bounded effective bank depth, storing both hard words costs a constant absorbed by $f_n(j)$; the raw MAP error must still meet the smaller endpoint, ensured by sufficiently small $\eta$. Nothing in this construction invokes uniformity of FW6 at arbitrary moving tolerance endpoints.

## 3. Stronger full-range SC6 law (optional)

The two upper restrictions on radius and pilot accuracy cannot simply be deleted from SC6. For example take clean banks, $K=n\to\infty$ with $f_n(K)=o(\beta^2)$, $H=0$, $d=2$ and $\beta\downarrow0$. The following cases are feasible but require an order-one additional rate, while $\mathcal S=O(\beta^2)$:

1. $\lambda=\beta^2$, with $\Delta(\lceil K/2\rceil)\le1/8$. Here $E h_\lambda(V_K)\ge (7/4)\beta^2-\beta^4>u$ but $h_\lambda^{-1}(u)>1/2$.
2. $\lambda=1$, $K\Gamma=2u$. Here $u<2u/(1+2u)\le E V_K^2\le4u$ by the moment bounds below. Even a perfect radius cannot offset this weak frame at small cost.

There is a matching uniform refinement. Keep the SC6 protocol, endpoints and group choices. Write $A_K=E V_K^2=1-\Delta(K)$ for a full $K$-pilot experiment. Under the constructive sensor and disk assumptions, **feasibility at some finite rate is equivalent to**
$$
 \vartheta\le q,\qquad E h_\lambda(V_K)\ge u. \tag{R1}
$$
Both are necessary by revealing all raw data in the primary comparison, and revealing the exact calibration sign and all pilots in the edit comparison. Both suffice by storing the two entire hard MAP words and all calibration signs, withholding the panel and using all pilots. This uses rate $3\ln2$, no primary probes, and the protected vote is exact on the calibration task. For the true radius feasibility check one must not replace $E h_\lambda(V_K)$ by $h_\lambda(\sqrt{A_K})$.

On (R1) let
$$
 a_K=\frac{1}{\sqrt{A_K}}
 \begin{cases}
 \sqrt{u}, & \lambda\ge\sqrt{u},\\
 (u+\lambda^2)/(2\lambda), & 0<\lambda<\sqrt{u}.
 \end{cases}
$$
The zero-radius or zero-pilot cases are excluded by (R1). Then, with absolute comparison constants in the same primary neighborhood,
$$
 r^*_{\rm pool}(\lambda)-r_{\rm pair}-R_c
 \ \asymp\ \mathcal S+(a_K^2-z^2)_+. \tag{R2}
$$
The lower estimate needs no symmetry or equivariant realizability assumption. The upper estimate needs those assumptions but **not** the three smallness/radius/accuracy restrictions in SC6. In SC6's upper regimes the added term is zero since $a_K^2\le (8/7)(1+7w/18)^2\beta^2<z^2$.

**Converse.** The function $h_\lambda$ is increasing and convex on the nonnegative axis; $y\mapsto h_\lambda(\sqrt y)$ is increasing and concave. Augment only the frame observations to all $K$ pilots. These are independent of the pre-pilot $b_f$, so
$$
 u\le E h_\lambda(b_f V_K)\le h_\lambda\!\left(\sqrt{A_K E b_f^2}\right).
$$
Thus $1\ge E b_f^2\ge a_K^2$. On the other hand, $E b_f^2\le\beta^2+E m^2\le\beta^2+2J$ by the read formula and the stop rule. Consequently $s\ge(a_K^2-\beta^2)/2-R_c\ge(a_K^2-z^2)/2$, since $7/18>w(200/221)$. Combine with the SC6 lower bound. This also quantifies the two counterexamples above.

**Pilot comparison.** For $P=\lceil K/2\rceil$,
$$
 \frac{K\Gamma}{1+K\Gamma}\le A_K\le \min(1,2K\Gamma),\qquad
 E V_P\ge\frac16\sqrt{A_K}. \tag{R3}
$$
The first inequality follows from $E[g\overline U]=\sqrt{K\Gamma}$ and Cauchy–Schwarz with $E[g\mid U]$. For the second, at each output orient a real projection along $Q_g$ and randomize to a sign of conditional mean equal to that projection of $g$. Under the uniform prior this sign is fair, while under the posterior its mean is $V_K$. Data processing bounds the posterior-to-prior KL below by $\Phi(V_K)\ge V_K^2/2$. Averaging gives $A_K\le2I(g;U)\le2K\Gamma$, the last inequality by comparing the translated complex Gaussian to the unshifted noise density and dropping output KL.

For the last inequality write $X=\operatorname{Re}g$ and $S=P\Gamma$. The sign of the real part of the normalized pilot sum has conditional mean $\operatorname{erf}(\sqrt S X)$, as real noise variance is $1/2$. Hence
$$
 E V_P\ge E[X\operatorname{erf}(\sqrt S X)]
 \ge \operatorname{erf}(1)\min(1,\sqrt S) E X^2
 \ge \tfrac13\min(1,\sqrt S).
$$
Use oddness, monotonicity and positive-half concavity, $\operatorname{erf}(1)>2/3$ by integrating $e^{-t^2}\ge1-t^2$ and $\pi<4$, and $E X^2\ge1/2$ for all listed groups. Since $K\le2P$, this implies (R3).

**Construction.** If $\vartheta+f_n(K)$ exceeds a fixed sufficiently small threshold, use the exact construction of (R1); its cost is absorbed. If $\lambda\ge\beta$ and $\mathcal B_n^\delta\le\delta/64$, use SC6's panel construction. Otherwise either the radius term is at least $\beta^2/9$ or the minimum term is at least $\delta/64\ge\beta^2/128$. Thus $a_K^2\le z^2+(a_K^2-z^2)_+$ is bounded by a constant times the new right side. For $a_K>3/20$ use (R1) again: $a_K^2-z^2>17/3600$ since $z\le2/15$.

In the remaining case use the usual small-error bank construction at $\lfloor K/2\rfloor$, no panel and $P=\lceil K/2\rceil$ pilots. Set every stop bias to at least $m=6a_K\le9/10$ with the uniform one-sided shells. Reliability holds since $a_K\ge\sqrt u>\beta>x$, and by convexity and (R3),
$$
 E h_\lambda(m V_P)\ge h_\lambda(m E V_P)
 \ge h_\lambda(a_K\sqrt{A_K})=u.
$$
The calibration rate is $O(m^2+\ln(en)/n)$ by bounded curvature on $[0,9/10]$ and the shell bound, while halving the primary budget changes $f_n$ by at most a constant factor. This proves (R2). The frame comparison uses the specified Gaussian experiment, not a claim for arbitrary pilot channels.

## 4. BK5b–d: audit of the cutoffs

* The mark reveals the rare state individually, not only the rare event. Its entropy is at most $\sum_{q_i<\theta}q_i(1+\ln(1/q_i))$. After removing it, weight the kept-state divergences by the original $q_i$ and compare to **one common** independent output reference using the mixture over all starting states. The kept KL path charges sum to at most $R(h)$. Zero rows are handled by continuity of $f_{1\pm\eta}$ and by evaluating negative powers only on positive row atoms. Only after comparing scores can the nonnegative $g,e$ sums be extended. $K=\varnothing$ needs the mark alone. The prefix argument replays the optimal policy on the same word, so the mark penalty enters the affine target only once. The displayed choices of $\eta$ give the claimed constants.
* In BK5c the miss posterior is $p(d-1)/(d-p)$. After a miss the selector's gain is $O_d(q)$, while another indicator gives $(q/(d-1))\ln(1/q)+O_d(q)$. At fixed $d>2/c$ and small enough $p$, the two-indicator hit flag is sufficient for the greedy transcript's information. $d$ must be fixed **before** sending $p$ to zero. The binary entropy asymptotics give the printed liminf with the stated denominator.
* The initial prior floor is not a posterior floor. For the BK5d prior cut the KL representation with the linear correction makes each discarded contribution at least $\pi/4$, including $q_i=0$. The resulting mark expectation is at most $\kappa G_j$. Replacing $G_j$ by $G_2$ in that term gives the printed denominator $1+\rho\kappa$; simply omitting the term would not work. The diameter cut and the TC cut have uniform constants after fixing $c$. Taking their minimum with the prior cut is valid.
* In the large-$L$ example, revealing the activation flag costs no selector information on its own. Given activation the latent single-indicator bit has entropy $h(1/d)$. This proves the TC cap even after false positives. The comparison of the two indicators to the no-signal pair uses convexity over the $d$ selector values; only two values change a marginal. By $T\perp J$, the extra selector gain at the second step is at most $\delta/d$. Both upper bounds on the pair hold for the same experiment; $\ln(1/p)=\min(\ln(1/\pi),\ln(1/d_0))$ and $\ln d>1$ justify the final minimum. All likelihood ratios on nonzero rows respect the requested cap for large $L$, including the reverse ratio on zero. The proof uses a **cap**, not an exact equality, on TC.
* At bounded $L$ the parity-plus-decoy example needs the stated supremum over greedy tie choices. At $B=0$ there cannot be a unique informative first column. The example would not establish the same lower bound under a best-tie convention. The proof makes no claim for a prescribed prior or a prescribed binary alphabet at each port.

## 5. Optional improvement of the BK5d comparison factor

The printed restriction $c<7/16$ is sufficient, but the same order law holds for
$$
 0<c<1-(1+\ln2)^{-2},\qquad .65<1-(1+\ln2)^{-2}<.66 . \tag{R4}
$$
Here is a proof. The much simpler intermediate improvement $c<5/9$ follows just by observing that a deterministic nonempty tree has one **common root**. In the score union include that one address and then at most $r-1$ others for each retained state, excluding the root. This replaces $r|K|$ by $1+(r-1)|K|$ for nonempty $K$, and replaces $4$ by $3$ in the two-read binary recurrence. For $K=\varnothing$ use just the mark.

For (R4), first sharpen the directional KL share. At a nondegenerate binary posterior, fix a state of mass $q\in(0,1)$ and a column with actual output law $\bar r=\sum_t q_t U^t$. Write $x$ for that state's posterior probability after reading. With
$$
 f_q(x)=x\ln(x/q)+q-x,\qquad
 D_q(x)=f_q(x)+f_{1-q}(1-x),
$$
the ratio $f_q''(x)/D_q''(x)=1-x$ decreases. Since each function and derivative vanishes at $q$, the ratio $f_q/D_q$ decreases as well: the derivative ratio is the weighted average of $1-u$ between $q$ and $x$ with weight $D_q''(u)$, then average that derivative ratio with weight $|D_q'(u)|$ on the same interval. The one-sided limits agree at $q$. Thus its maximum is at $x=0$. Integrating with respect to $\bar r$ gives
$$
 q D(U^t\Vert\bar r)\le a(q)\Delta_i,\quad
 a(q)=\frac{q}{-\ln(1-q)},\qquad
 a(q)+a(1-q)\le1/\ln2 .
$$
Indeed $a(q)=\int_0^1(1-q)^v\,dv$ and concavity of $x^v$ gives the last bound. A single-state posterior has zero information.

One cannot simply replace the frozen output reference by $\bar r_i$, since it need not dominate the original rows. For a fixed $0<l<1$ use instead
$$
 r_i'=(1-l)\bar r_i+l r_i,\qquad r_i=\sum_t q_t W_i^t .
$$
In the BK5 score comparison the likelihood envelope grows by a factor at most $1/l$. For $L=B$ or $L=\ln(1/\theta)$ as appropriate, take $C=(1+\eta)e^{2\eta(L+\ln(1/l))}/(1-\eta)$, $b=1+(1+C)/\eta$. For fixed $l$ one can make $C\le1+\epsilon$ and $b=O_{\epsilon,l}(1+L)$ as before. The $d^\pm$ proof is unchanged with $r_i'$; for the actual row comparison use
$$
 D(U_i^t\Vert r_i')\le(1-l)D(U_i^t\Vert\bar r_i)+lD(U_i^t\Vert r_i)
$$
by convexity in the reference. Summed over retained states the root contributes at most $\max_i\Delta_i+l a_{i_*}$ before multiplying by $C$. For each state select at most one further address other than the root. The $(1-l)$ part of these further contributions is at most $(1-l)(\max_i\Delta_i)/\ln2$ by the directional inequality. For the $l$ part group repeated addresses, extend to all states at each, and use the original mixture identity. Its cost is at most $l(2\max_i\Delta_i+\sum_{i\ne i_*}a_i)$. The additional $e$-charges are bounded by $(1/\eta-1)\sum_i a_i$ since no state uses an address twice. BK3 therefore gives
$$
 V_2(h)\le H(M_h)+X\max_i\Delta_i+b R(h),\qquad
 X=C[1+(1-l)/\ln2+2l]
$$
with zero mark cost in the finite-diameter cut. The prior and TC cuts keep precisely their former mark bounds. Sending $l$ and then $\epsilon$ sufficiently small gives $\rho_2(X)>c$ for every $c$ in (R4), after which the prior-cut $t$ can be made small as in BK5d. The lower construction already works for every fixed $c>0$. This argument does not characterize the largest possible comparison factor.

## 6. Replay

Run `python -B -X utf8 repro/check_review_scaling.py`. I also ran the isolated `-s -S` variant and verified that optimization is rejected. The verifier imports only the standard library. Its rational log enclosures reduce to $[3/4,3/2]$, use $|y|\le1/5$, and round outwards with an explicit tail check. It independently enumerates parity leaves, checks all SC5 branches and dual margins on rational competitors, brackets the tangent and quadratic coefficient, tests moving strengths and one-sided rounding, and evaluates finite Bellman trees with incompatible row supports and shared perturbations. The selector tests use all three cutoff bottlenecks and the infinite-diameter case. Extra checks cover the directional bound and constants for the full-range refinement. Enclosure overlap is a consistency check, not a proof of an identity or a substitute for the analytical continuum arguments.
