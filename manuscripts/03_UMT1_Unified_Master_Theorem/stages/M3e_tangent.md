## Theorem III-E. A different four-way law at the first binding edit

The positive multiplier in SC1 is consequential. If the old optimal service is **just sufficient** for the ideal edit, paying for a small deficiency is a second-order problem. Even a symmetric protected disk can now have a quartic rather than a quadratic price. Moreover the frame loss can enter squared. We give the exact local coefficient at a fixed pilot allocation, and a full-range uniform order theorem for both acquisition orders.

### QC1. Move the target to the old optimum

Take the same bank specifications, signs, fresh frame and realization assumptions as before, with either $(\beta,t)=(3/5,2/5)$ or $0<\beta\le1/10,t=3\beta/5$. In QC1–QC4a and the tangent case of QC5, **replace** the former stop contact $4\beta/3$ by the FW7b tangent:
$$
 z=x_t,\qquad w=1/1024,\qquad C=w(z-t),\qquad
 x=t+C,\quad u=\beta^2+w(z^2-\beta^2),\quad R_0=w\Phi(z).
$$
Keep the paid reliability requirement $x$, but require a squared gain of at least $U=u+\eta$, where $0\le\eta\le\beta^2/10$, i.e. both polarity losses at most $1-U$. Then
$$
  11\beta/10<z<4\beta/3,\qquad
 A=\frac{z^2-\beta^2}{z-t},\qquad
 D_* = 2z-A=\frac{(z-t)^2+\beta^2-t^2}{z-t}\asymp\beta .
$$
For small $\beta$ the lower comparison follows by testing the tangent function at $11\beta/10$: after division by $\beta^2$ it is at most $(.5)(1.1)/(1-.11^2)-1.1^2/2<0$. The upper comparison is SC6. At the fixed contact test $.66,.80$ by the FW8 log series. In particular $t<x<\beta<z$.

The protected-only clean intercept is $r_{\rm pair}+R_0$. The paid menu and FW7b give this for the ordered protocol. For FI1's enlarged lower class use the all-raw posterior there. At a read with $m>\beta$ the reliability $m-(\beta-t)$ is smaller than the stop reliability. At smaller $m$ it is $t$. Consequently the FW7b tangent still supports the enlarged set, and the same construction attains the unrestricted-depth intercept. An edit in a known frame costs **nothing extra** at $\eta=0,\lambda\ge z$. The statements below concern the excess above this protected-only rate.

### QC2. Exact near-contact solution and the mixed leading term

First let pilots come after the protected calibration and allocate a fixed $P$ to them, or supply a known frame ($V_P=1$). Retain full calibration capacity and lookahead. Set
$$
 \Delta=1-E V_P^2,\quad H(b)=E h_\lambda(bV_P),\quad
 A'=\frac{U-H(\beta)}{C}.
$$
Here $H(b)$ is a gain function, not the horizon. For $\eta/\beta^2+\Delta+(z-\lambda)_+/\beta$ sufficiently small uniformly in the stated regimes, the exact extra **calibration** rate over $R_0$ is
$$
 \boxed{\quad
 R_{\rm add}=\frac{C}{m-t}\Phi(m)-R_0,\qquad
 H(m)-H(\beta)=A'(m-t),\quad m\ge z
 \quad}\tag{QC2}
$$
using the unique root near $z$. This is an exact posterior-menu result, hence also the asymptotic clean excess with growing bank depth and length at fixed menu parameters. For $\eta/\beta^2+\Delta+(z-\lambda)_+/\beta\to0$, with the numerator below nonzero, uniformly
$$
 \boxed{\quad
 R_{\rm add}\sim
 \frac{\Phi''(z)}{2w D_*^2}
       \left[\eta+u\Delta+w(z-\lambda)_+^2\right]^2 .
 \quad} \tag{QC2a}
$$
If the bracket vanishes, the extra rate is exactly zero. In particular a known frame at the old target gives $R_{\rm add}\sim w\Phi''(z)(z-\lambda)^4/(2D_*^2)$ as $\lambda\uparrow z$ at fixed $\beta$. At sufficient radius the pilot price is instead asymptotic to a constant times $\Delta^2$ at fixed $\beta$ and $\eta=0$. Losses add **before** squaring. These are not leading constants for the finite-bank correction.

**Proof.** For this neighborhood $\lambda>\beta$, so $H(\beta)=(1-\Delta)\beta^2$. We have $H'(b)=2E[V_P\min(b V_P,\lambda)]$ with Lipschitz constant at most two, by bounded differentiation. Thus $A'=A+o(\beta)$ and $H'(z)=2z+o(\beta)$. The negative of the root equation's left minus right side at $z$ is
$$
 d_0=\frac{\eta+u\Delta}{w}+E(zV_P-\lambda)_+^2\ge0 .
$$
The last expectation differs from $(z-\lambda)_+^2$ by at most $2z(z-\lambda)_+ E(1-V_P)\le2z(z-\lambda)_+\Delta$. Since $D_*\asymp\beta$ and $d_0=o(\beta^2)$, the slope is positive on a uniform small neighborhood on the scale $\beta$. There is a unique root there with $m-z=(1+o(1))d_0/D_*$ for positive deficit, or $m=z$ otherwise. All estimates follow by taking that neighborhood sufficiently small, and do not require a relation between the two limits $\Delta\to0$ and $\beta\to0$.

Stop with weight $v=C/(m-t)$ at bias $m$, and read at zero otherwise. This realizes both targets with equality. For the supporting lower bound use
$$
 \chi=\frac{(m-t)\Phi'(m)-\Phi(m)}
                {(m-t)H'(m)-H(m)+H(\beta)},\qquad
 \alpha=\Phi'(m)-\chi H'(m).
$$
The numerator is nonnegative and $o(\beta^2)$ by the tangent identity and the derivative $(m-t)\Phi''(m)$. The denominator is $(m-t)(H'(m)-A')\asymp\beta^2$. Thus $\chi=o(1)$ and $\alpha>0$. The stop graph $\Phi(b)-\alpha b-\chi H(b)$ is strictly convex with derivative zero at $m$ because $\Phi''\ge1$ and $H'$ is 2-Lipschitz. On a read at prior magnitude $b\le t$ the terminal benefit is at most $(1-\Delta)g_1(b)$ with equality at zero, so its excess over read zero is at most $b^2$. Since $\Phi(b)\ge b^2/2$ and paid reliability is constant on reads, the priced minimum is at zero. The price equations give identical minima on the two modes. Integration proves the lower bound, including withheld stops. The construction uses biases away from the wrong decision regions, with $v$ bounded below in this regime; FW6 or the one-sided rounding below gives the coding match. Finally
$$
 R_{\rm add}=v[\Phi(m)-\Phi(z)-\Phi'(z)(m-z)]
$$
by the tangent equation. Uniform continuity of $\Phi''$ on the compact bias range and $v\to w$ give QC2a. $\square$

**Finite values at the fixed contact.** For $\beta=3/5,t=2/5$, let $C_\lambda=w\Phi''(z)/(2D_*^2)$ and $C_g=u^2\Phi''(z)/(2wD_*^2)$. The respective open intervals for $z,C_\lambda,C_g$ have lower endpoints
$$
 (0.716558703073,\ 0.001115856038,\ 151.766032593999)
$$
and width $10^{-12}$ each. Bisect the increasing tangent expression from $.66$ to $.80$ for at most 83 steps using FW8's log enclosure, retaining the entire previous bracket if a sign is unresolved. Substitute in the rational expressions above using interval endpoints for each operation, including $\Phi''(z)=1/(1-z^2)$. The arithmetic is in `repro/check_tangent.py`. These are coefficients of different small parameters, not absolute estimates of a resource in a finite deployment.

### QC3. Uniform joint law for both acquisition orders

Restore $H$ for the stopping horizon and $d$ for the panel length. Let the ordered protocol have the SC7 bank specifications, and the interleaved protocol the fixed deployment reserve of FI1. Use $\delta=\Phi(\beta)$ and $L=K-d$. When $K,H\ge d$ put
$$
 \mathcal B_{\rm ord}=\min_{0\le j\le L}\{f_n(j)+\delta\,\Delta(L-j)^2\},
 \qquad
 \mathcal B_{\rm free}=f_n(L)+\delta\,\Delta(L)^2 ,
$$
with integer arguments. Otherwise set both to $+\infty$. Replace the target $u$ in the test SC7 and the definition of $a_K$ by $U$. That test remains necessary and sufficient for feasibility under the same realization conditions. On it the two optimal rates, with $i\in\{\mathrm{ord},\mathrm{free}\}$, satisfy
$$
 \boxed{\begin{aligned}
 r_i^*-r_{\rm pair}-R_0\asymp\
 &\vartheta+f_n(K)+(a_K^2-z^2)_+\\
 &+\frac{(\eta+(z-\lambda)_+^2)^2}{\beta^2}
   +\min\{\delta,\mathcal B_i\}.
 \end{aligned}} \tag{QC3}
$$
The comparison is uniform in $n,K,H,d,\Gamma$, the frame group/order, $\beta$ in the two regimes, $\lambda\in[0,1]$ and $\eta$ in the stated interval, throughout the indicated small primary neighborhoods. As in SC7 the lower bound does not require a realizable disk or an invariant symmetric MAP. For the upper bound both are required. In particular, at a fixed nonzero $\beta$, sufficient edit radius and $\eta=0$, the circle energy needed for the pilot part of a small allowance $s$ is of order $s^{-1/2}$, not $s^{-1}$ as at the positive-price contact of SC4. This describes the **frame term**, not the cost of reading the banks.

**Lower bound.** Put $s=r-r_{\rm pair}-R_0$. Use the *actual* pre-panel bias $m$ and $J$ in the ordered case and FI2's *auxiliary* bias and $J_*$ in the unrestricted case, writing $J'$ for the appropriate cost. Write $A_c$ for completion, $v=\Pr(A_c^c)$ and define the reliability and squared-mean upper variables as in FI2. Write $a_+$ for the nonnegative mean reliability excess over $x$ and $g_+$ for the mean squared-magnitude excess over **$u$**, not $U$. In particular $g_+\ge\eta$. With $E_2=E(m-z1_{A_c^c})^2$ we have
$$
 s\ge J'-R_0+\mathscr L^+/(2n)
 \ge E_2/32+\Phi'(z)a_++\mathscr L^+/(2n).
 \tag{QC3a}
$$
This is FI2a with $\chi=0$: the stop graph has curvature at least one and the read price at high $m$ gives the surplus $\Phi'(z)(\beta-t)\ge\beta^2/3$ above the stop slack. The contact equality at read zero is the defining tangent identity. The ordered menu is a subset. The sensor cut still gives $s\gtrsim\vartheta$. Give all $K$ pilots and, in the free case, all panel replies. As in SC7 and FI2, $a_K^2\le\beta^2+2J'$ and $R_0\le(z^2-\beta^2)/2$ by QC1's bounds. This proves the additional weak-frame charge, and the feasibility argument is unchanged.

The reliability identity and Cauchy–Schwarz yield
$$
 |(v-w)(z-t)-a_+|\le \sqrt{E_2},\qquad
 |v-w|\lesssim s/\beta^2+\sqrt{s}/\beta .
$$
Indeed the differences from the ideal two-mode reliabilities $z,t$ are $m-z$ and $(m-\beta)_+$, respectively. For the squared magnitudes, subtract $\beta^2+v(z^2-\beta^2)$. The absolute difference is at most $2z\sqrt{E_2}+E_2$ by expanding the stops and using $0\le g_1(m)-\beta^2\le m^2$. Thus
$$
 0\le g_+\lesssim\beta\sqrt{s}+s .
 \tag{QC3b}
$$
Unlike FI2b there is no positive linear price for this excess. This is where the squared terms in QC3 originate.

Throughout, $s\gtrsim f_n(K)$: apply AR1K directly for ordered readers. For free readers use FI2's untruncated simulation when $\beta\le.01$; when $\beta>.01$ this bound is automatic outside $s<c\beta^2$ for any fixed $c>0$, and follows inside from the next truncation. In the region $s\ge c\beta^2$ the two other unproved terms of QC3 are $O(\beta^2)$, finishing the lower bound there. Choose $c$ sufficiently small and work henceforth in $s<c\beta^2$. Then
$$
 w/2<v<2w,\qquad E m\le zv+\sqrt{32s}.
$$
In particular completion is possible, so $K,H\ge d$. On noncompletion $b'=m$, where $b'$ is the terminal bias at the relevant background. As in SC3a, the excess $g_+$ covers $\eta$ plus the mean of $(b'-\lambda)_+^2$, even with selection of pilots: apply the pointwise inequality to the posterior for the actual pilot count. Consequently
$$
 v(z-\lambda)_+^2\le 2E_2+2g_+,\qquad
 \eta+(z-\lambda)_+^2\lesssim\beta\sqrt s .
$$
This proves the radius and demand term.

For ordered probes the quantile in SC2 applies unchanged since $v<2w<\gamma$. At its integer $j$ the primary charge is at least a constant times $f_n(j)$ and a mass at least $\gamma/2$ of completed paths has at most $L-j$ pilots available **before seeing any pilot**, with terminal bias at least $\beta-t\ge\beta/3$. Hence $g_+\gtrsim\beta^2\Delta(L-j)$. By QC3b, $s\gtrsim\delta\Delta(L-j)^2$.

For free interleaving the truncation at $L$ of FI2 costs at most $v/2+\beta(zv+\sqrt{32s})/2<3\gamma/4$ for sufficiently small $c$. Hence $s\gtrsim f_n(L)$. The selected-event calculation there did not use a price on the frame. It gives
$$
 g_+\ge\beta^2\{\Pr(m\le t)\Delta(L)-\Pr(A_c^c,m\le t)\}
 \ge\beta^2[.99\Delta(L)-O(s/\beta^2)] .
$$
Here $z-t\ge(11/10-2/3)\beta$, so $\Pr(A_c^c,m\le t)\le E_2/(z-t)^2$, while $\Pr(m>t)\le v+E_2/t^2$. Again $s\gtrsim\delta\Delta(L)^2$. Taking a fixed fraction of the sum of the proved bounds suffices; none requires charging the same resource twice. This completes the converse.

**Upper bound.** Denote the right side of QC3 by $S$. Whenever $S\ge c'\beta^2$ for a fixed small $c'>0$, we have $a_K^2\le z^2+(a_K^2-z^2)_+\lesssim S$. Use SC7's no-panel scheme with $U$ in place of $u$. Its only target-specific requirement was $a_K\ge\sqrt U>\beta>x$, and it costs at most $O(\vartheta+f_n(K)+a_K^2)$ above the primary intercept. This covers the entire weak-frame and short-test range on the feasible set.

Otherwise, by choosing $c'$ sufficiently small, $K,H\ge d$ and the minimizing ordered split or the free choice $L$ gives sufficiently large effective bank depth and sufficiently small mean frame error. More precisely use $j$ and $L-j$ pilots in the ordered case, and in the free case use FI3 and the bank code of FI4. For the pilot counts here $P$ denotes the actual count; put $\bar\Delta=E(1-V_P^2)$. The primary excess is at most $O(\vartheta+f_n(j))$ or $O(\vartheta+f_n(L))$ respectively. Also
$$
 \bar\Delta\le\Delta(L-j)\ \text{or}\ C_0\Delta(L),\qquad
 \eta/\beta^2+\bar\Delta+(z-\lambda)_+/\beta=O((c')^{1/4})
$$
for $c'\le1$, with the bounds in the respective protocols. The panel and calibration archive are independent of this choice of pilot schedule. For the construction alone we may use the QC2 mixture with $H(b)=E h_\lambda(b V_P)$ for that schedule. Indeed the calculation of the **achievable** gain uses only the distribution of this posterior amplitude, independent of the calibration sign and of the intended read/stop position. The primary vote, even on the long-pilot branch, is supplied to the editor and disappears on squaring. The reliability objective is unchanged. By QC2,
$$
 R_{\rm add}
 \lesssim \frac{[\eta+u\bar\Delta+w(z-\lambda)_+^2]^2}{\beta^2}
 \lesssim \frac{[\eta+(z-\lambda)_+^2]^2}{\beta^2}
           +\delta\bar\Delta^2 .
$$
This use of the asymptotic formula as a bound is uniform by its proof. No assertion of fixed-schedule optimality is transferred to a pilot-dependent menu.

For clarity on finite length, take $\lceil nv\rceil$ stops with $v=C/(m-t)\ge w/2$ and round the bias upwards by the one-sided shell construction following GX4b. This costs $v\Phi(m)+O(\ln(en)/n)$ uniformly: $m\ge z>t$, $m=z+o(\beta)$ as the normalized inputs vanish, and the error fractions stay away from zero and one. The remaining positions use no sign label and are read at prior bias zero. Increasing the weight and biases of the stops does not decrease the two gains since $m\ge z>\beta>t$ and $h_\lambda$ increases. This proof tolerates arbitrarily small $\beta$ without requiring a fixed distance to the stop tie. The decoder uses the **actual** posterior. The FW2 test is sound at each reached decision. GX1 implements the protected edit and the direct product of the bank and calibration labels is a single equivariant archive. This proves QC3. $\square$

### QC4. What changes in the scheduling separation

Use FI5's parameters except for QC1's fixed tangent contact, $\eta=0$ and $\Gamma=(\ln L)/(2L)$. Then
$$
 r^*_{\rm free}-r_{\rm pair}-R_0\asymp\frac{\ln L}{L},\qquad
 r^*_{\rm ord}-r_{\rm pair}-R_0\asymp\frac{(\ln L)^2}{L\ln\ln L}.
 \tag{QC4}
$$
Indeed $A_K\to1$ and $u<z^2$ so the weak-frame term vanishes. GX2a gives $\Delta(L)^2\asymp1/(L\ln L)$. At $j\asymp L\ln\ln L/\ln L$ with $j=o(L)$ it gives
$\Delta(L-j)^2\asymp e^{j\ln L/L}/(L\ln L)$.
Use the floor of $L\ln\ln L/\ln L$ for the ordered upper bound and split at four times this value for the lower bound, using monotonicity on either side as in FI5. Thus the same scheduling separation occurs at **half** the logarithmic pilot energy. Neither the power of a radius shortfall nor the frame penalty can be specified by group dimension and conditional TC alone.

### QC4a. An explicit uniform neighborhood for the mixed coefficient

In QC2 set
$$
 d=\frac{\eta+u\Delta}{w}+(z-\lambda)_+^2,\qquad
 e=\sqrt d/\beta .
$$
This $d$ is a deficit, not the number of signs. If $0<e\le1/64$, the root and dual certificate of QC2 work, and
$$
 1-e/4\ \le\
 \frac{R_{\rm add}}{w\Phi''(z)d^2/(2D_*^2)}
 \ \le\ 1+9e .\tag{QC4a}
$$
These constants are absolute over both parameter regimes, even for any independent posterior amplitude in $[0,1]$ in the fixed-schedule argument.

**Proof.** Use $z-t\ge13\beta/30$ and $7\beta/5<D_*\le2\beta$, the latter from $(z-t)+(\beta^2-t^2)/(z-t)$ using the geometric mean below and $\beta-t\le z-t\le\beta+t$ above. We have $\lambda>\beta$ and $\Delta\le w e^2$. The actual deficit $d_0$ in QC2 lies between $(1-e/384)d$ and $d$ since $2z(z-\lambda)_+\Delta\le(8w/3)ed$. Also $0\le A'-A\le3e^2\beta$, $2z-3e\beta\le H'(z)\le2z$. Thus $H'(z)-A'\ge4\beta/3$ and the slope thereafter is nondecreasing. The root displacement $\xi=m-z$ satisfies $0<\xi\le3d/(4\beta)$ so $m<.801$. The mean slope between $z,m$ lies in $[D_*-4e\beta,D_*+2e^2\beta]$. Therefore
$$
 1-e/16\le \xi D_*/d\le 1+4e .
$$
Indeed $(1-e/384)/(1+2e^2)\ge1-e/16$ and $(1-3e)^{-1}\le 1+4e$. In the pricing formula the numerator is at most $3(m-t)\xi$ and its denominator at least $(m-t)4\beta/3$. Hence $\chi\le2e^2$ and $\alpha\ge m(1-2\chi)>\beta$. These signs suffice, and even rule out extra high-bias reads outside the sound menu by $\alpha(\beta-t)>\chi\beta^2$. Now $1-2e^2\le v/w\le1$ and $\Phi''(m)/\Phi''(z)\le1+3e^2$ by $m<.801$ and the bound on $\xi$. Applying the integral Taylor bounds to the final QC2 identity gives the result by $(1-2e^2)(1-e/16)^2\ge1-e/4$ and $(1+3e^2)(1+4e)^2\le1+9e$. $\square$

### QC5. Uniform maximal scheduling gap, including resolution and blocklength

Here $e$ again denotes Euler’s number, not a normalized deficit. We give an order upper bound on **all** gaps of the FI5 and QC4 kind, as well as an attaining choice of pilot energy. Compare the same endpoints and use the fixed deployment reserve of FI1 for both schedules. Assume $K,H\ge d$, $L=K-d\ge1$, $N=\min(n,L)$, $k=1$ at the positive-price contacts (SC7a and FI1) or $k=2$ at the tangent contacts (QC3). Use $\kappa=\sin(\pi/M)$ for $C_M$, and $\kappa=0$ for $U(1)$. Define
$$
 Q=\frac{\delta\kappa^{2k}}{f_n(L)},\qquad
 T=\frac{N}{L}\ln(e+Q),\qquad
 \mathcal A=\frac{1+T}{\ln(e+T)}.\tag{QC5}
$$
The ratio of ordered to free **excess rates over their common clean contact intercept** is $O(\mathcal A)$ uniformly on the common feasible domain with the symmetry and disk hypotheses. For clean banks, $\lambda=1$ and at the tangent contact $\eta=0$, the supremum of this ratio over feasible pilot SNRs is $\Theta(\mathcal A)$ uniformly. In particular, the two displayed scheduling examples in the manuscript achieve the largest possible order $\ln L/\ln\ln L$ at growing $L$, no such divergence occurs for the circle, and an extremely long read cap compared to blocklength can remove it even on a discrete group.

**Upper bound.** The common nonnegative terms cancel from the question of an upper ratio. It suffices to compare
$$
 B_{\rm ord}=\min_{0\le j\le L}\{f_n(j)+\delta\,\Delta(L-j)^k\},\qquad
 B_{\rm free}=f_n(L)+\delta\,\Delta(L)^k .
$$
Both are subject to the same minimum with $\delta$ in the actual estimates. Clearly $B_{\rm ord}\ge B_{\rm free}$. For the circle a half split suffices by GX2. For finite groups put $x=L\Gamma\kappa^2$ and take $j=\lfloor N/(8k\mathcal A)\rfloor$. Here $\mathcal A\ge1$ by $\ln(e+T)\le1+T$. Then $f_n(j)\le16k\mathcal A f_n(L)$, by the floor estimate for positive $j$ and $N<8k\mathcal A$ for $j=0$. With $x'=x(1-j/L)\ge7x/8$, bounded $x\le2$ gives a bounded frame ratio by GX2a (when the two energies straddle one, both MMSEs are comparable to $\kappa^2$). For $x>4\ln(e+Q)$ the frame term alone at $L-j$ is $O(f_n(L))$, by $Q e^{-kx'}=O(1)$. For the remaining $x>2$,
$$
 \frac{\Delta(L-j)^k}{\Delta(L)^k}
 \lesssim \exp(kxj/L)
 \le \exp(T/(2\mathcal A))
 \le \sqrt{e+T}\le3\mathcal A .
$$
The last inequality follows from $\ln a\le\sqrt a$ for $a\ge1$ and $e+T\le3(1+T)$. This proves the uniform upper bound. If $K<d$, $H<d$, or $L=0$, the two formulas have the same order directly without defining $T$.

**Attainment.** For bounded $T$ a constant lower ratio follows from $B_{\rm ord}\ge B_{\rm free}$; sufficiently large $\Gamma$ is feasible. Suppose $T\to\infty$, hence $Q\to\infty$ and the group is finite. Choose $x>0$ uniquely by
$$
                   e^{kx}(1+\sqrt x)^k=Q,\qquad
                   \Gamma=x/(L\kappa^2).
$$
Then $kx\sim\ln Q$, and $\delta\,\Delta(L)^k\asymp f_n(L)$. This also implies $\Delta(K)\le\Delta(L)=o(1)$, because $Q\le\delta/f_n(L)$. Hence the weak-frame term vanishes: the ratio of the squared target to $z^2$ is uniformly below one by the contact bounds and $\lambda=1$. The exact feasibility conditions hold. The free excess is $\asymp f_n(L)$ since $K\ge L$. For the ordered term split at $j_*=\lceil4N\ln T/T\rceil$. Since $T\le\ln(e+N)$, we have $j_*=o(N)$ and $\ln j_*\sim\ln N$. For $j\le j_*$,
$$
 f_n(j)\ge f_n(j_*)\asymp \mathcal A f_n(L).
$$
For larger $j$ the frame charge is at least that at $j_*$. Relative to $\delta\Delta(L)^k$ this is at least a constant times $\exp(kxj_*/L)\ge T^2$ for sufficiently large $T$, using GX2a, $x(1-j_*/L)\to\infty$ and $kx\ge(\ln(e+Q))/2$. The minimum with $\delta$ cannot truncate the lower bound, since $\mathcal A f_n(L)/\delta\le\mathcal A/Q\to0$. This proves the matching order for the supremum. Finally $T\le\ln(e+L)$ and $(1+t)/\ln(e+t)$ increases for $t\ge0$, so the two example rates in FI5 and QC4 already give the worst possible order as a function of $L$. $\square$
