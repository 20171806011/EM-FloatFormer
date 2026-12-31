## Theorem III-C. One shared hard cap, with data-dependent allocation

The separation of acquisition costs is not automatic. A rare expensive service can be placed on an unusually cheap branch of another. The following result allows **adaptive reuse of the remaining budget** and prices all three read types together. It needs a demand large enough to force the panel on almost all paths. Its main device is a depth quantile on just those paths, not an assumed deterministic split.

### SC1. Ordered protocol and an exposed contact

Use GX1's raw banks, calibration and independent fresh frame. Choose the endpoint reference neighborhood small enough for FW4 at both gaps $\gamma,\gamma/4$. Take $\lambda=1$, $\beta=3/5$, $t=2/5$, and FW4's endpoints and deployed error with $\gamma=1/100$. One archive, possibly stochastic, is used for all tasks. The cap $K$ and lookahead $H$ are nonnegative integers. The letter $w$ below denotes a mixture weight, not the panel's total protected price $(\beta-t)/2=1/10$. In place of fixed allocations:

1. The protected primary reader stops at an adapted random depth $N\le K$ and outputs the frozen vote. Repeat probes are unnecessary and may be simulated from memory. The depth may depend on the question, label, coins and acquired values.
2. Before the fresh panel, its cap may be chosen by the actual record and independent coins, anywhere from zero to $\min(d,K-N)$; include the choice in the context. Apply the FW1 $H$-step test, requiring almost-sure soundness for this cap. A completed panel consumes $d\ge2$ units, a stop none. Write $A$ for the completion event. A tie can be split by independent coins. By FW2, $A$ is decided before the signs; no sound mode buys a strict partial panel. All unused capacity is available for pilots.
3. Only now is the frame used. Take any adapted number of pilots within the remaining pathwise budget, and produce the protected complex edit as in GX1. No further observation of the calibration sign is permitted after that decision. The old answers cannot be revised. In particular the panel is **not** available before the bank decision and the pilots are **not** information about the banks or the sign.

This permits public lotteries, arbitrary dependence of the allocation on the first transcript, and reserving no probes for a later service. It does not let an earlier predictor see the later service. Set
$$
 z=4/5,\quad w=1/1024,\qquad
 x=t+w(z-t),\qquad u=\beta^2+w(z^2-\beta^2),\qquad
 D=(1-x)/2,\quad T=1-u,\quad R_c=w\Phi(z).
$$
Let $m$ be the absolute calibration bias just before the panel, $b_f$ its absolute posterior bias after calibration and $a_f$ the conditional paid reliability (one minus twice the paid loss). Write $g_f=E[b_f^2|\text{pre-panel context}]$, including the choice of mode in that context. On a read $(a_f,g_f)=(t,g_1(m))$ and $m\le t$, on a stop $(a_f,g_f)=(m,m^2)$. A stop with $m<t$ is possible when capacity is withheld. Let $\alpha,\chi>0$ be the GX4 multipliers at $m=z$. Then
$$
 \Phi(m)\ \ge\ R_c+\alpha(a_f-x)+\chi(g_f-u).
 \tag{SC1}
$$
Indeed the proof at GX4 supports all read points and the stop graph on the **whole** interval $[0,1]$ (the stop function is strictly convex with minimum at $z$). The line is tight at read zero and stop $z$, with weights $1-w,w$. Thus even when the allocation is variable the clean known-frame intercept is $r_{\rm pair}(p,q)+R_c$. Its excess over the protected-only unrestricted clean rate is
$$
 \epsilon_c=w\{\Phi(z)-(z-t)\operatorname{atanh}(x_t)\}>0
$$
by FW7b and $x<x_t<z$ from FW8. This is a two-constraint contact with positive multipliers, not a free calibration branch.


### SC2. The shared-cap theorem

Let $f_n(j)=\ln(e l)/l$, $l=\min(n,\max(1,j))$, and write $\Delta(P)$ for GX1's frame loss at $P$ pilots with the specified $G,\Gamma$. For $K\ge d$ define the **integer** functional
$$
 \mathcal B_n(K)=
   \min_{0\le j\le K-d}\{f_n(j)+\Delta(K-d-j)\}.
$$
Let $r^*_{\rm pool}$ be the infimum label rate in SC1 and $\vartheta$ the raw-cell MAP error. Uniformly over $G=C_M$ ($M\ge2$) or $U(1)$, panel lengths, positive pilot SNRs, lengths and budgets in this protocol, the following conclusions hold.

* When $K<d$ or $H<d$, every feasible code has $r\ge r_{\rm pair}+\Phi(x)$, strictly above $r_{\rm pair}+R_c$. More generally the literal short test at $H<d$ incurs strictly premature stops on probability at least
$$
 \left[\Pr\{\ell=d\}-\frac{r-r_{\rm pair}}{\Phi(t)}\right]_+ ,
 \tag{SC2a}
$$
where $\ell$ is the chosen cap. This last bound requires only the bank specifications, not the calibration or edit targets or soundness. Withholding capacity avoids this event but does not avoid the first rate bound under the targets.
* At $K,H\ge d$, there exist constants $c,C,\eta>0$ independent of the varying parameters above such that
$$
 \boxed{\quad
 c[\vartheta+\mathcal B_n(K)]\ \le\
 r^*_{\rm pool}-r_{\rm pair}-R_c\
 \le C[\vartheta+\mathcal B_n(K)] .
 \quad} \tag{SC2}
$$
The lower bound applies throughout the stated noncritical neighborhood, even without equivariance. The upper bound requires $\vartheta+\mathcal B_n(K)\le\eta$ and a pathwise invariant symmetric MAP statistic as in GX3. It is equivariant. The minimum inside $\mathcal B_n$ is not an assumption about the converse code. It arises **from** an arbitrary ordered policy.

**Proof, common accounting.** Put $J=E\Phi(m)$, $s=r-r_{\rm pair}-R_c$. The posterior before the panel includes the full decision context, not a simulator's latent tape. FW4b and GX3 with the actual information charge give
$$
 r\ge J+r_{\rm pair}/c_s,\qquad
 r\ge J+r_{\rm pair}+\mathscr L^+/(2n),
 \tag{SC2b}
$$
where $c_s=c(1-2\vartheta)$ is EQ3's coefficient and the second bound uses the independent simulation table and four costs **on the same enlarged background**, dropping the nonnegative endpoint penalties. Neither argument requires a fixed allocation, since the extra conditioning is used only to simulate the primary record. For zero $c_s$ the first cut makes the task impossible. The sensor charge is bounded below by a constant times $\vartheta$: for $\vartheta\le1/4$ use $c_s=1-2\vartheta$; otherwise $c_s\le c(1/2)<1$ by the monotonicity in EQ3. The primary rate is bounded away from zero.

If there is no completion, the paid reliability target implies $E m\ge x$, and Jensen gives $J\ge\Phi(x)$. In a short literal test every case with cap $d$ and $m<t$ is premature relative to the true remaining paid optimum. Markov gives $\Pr(m\ge t)\le J/\Phi(t)$, proving SC2a. In every regime the achieved squared error is at least
$$
 1-E b_f^2+E[b_f^2\Delta(K-N-d1_A)] .
$$
Indeed after conditioning on the entire calibration transcript the hypothetical remaining frame experiment with all available pilots can simulate any adapted rule. Its best risk is given by GX1a. This argument applies to either polarity. Thus $E b_f^2\ge u+E[b_f^2\Delta(K-N-d1_A)]$ and $E a_f\ge x$. Integrating SC1 gives
$$
 J\ge R_c+\chi\,E[b_f^2\Delta(K-N-d1_A)].
 \tag{SC2c}
$$
This is the charge for frame uncertainty in the *same* entropy budget as the depth obstruction.


**Proof, the quantile cut.** Work in a common FW4 reference neighborhood for gaps $\gamma$ and $\gamma/4$. If $1-\Pr(A)=v>0$, paid reliability implies
$$
 E[m\mid A^c]\ge t+(x-t)/v\ge t .
$$
Consequently $v\Phi(t)\le J\le R_c+s$ by convexity; this also holds at $v=0$. Now $R_c<\gamma\Phi(t)$ since $\Phi(z)<\ln 2<.7$, $w=1/1024$ and $\Phi(t)\ge t^2/2=.08$. If $s\ge\gamma\Phi(t)-R_c$, the lower bound in SC2 follows by reducing its constant, since $\vartheta+\mathcal B_n(K)\le 5/2$. Otherwise $v<\gamma$.

Choose the **largest** integer $0\le j\le K-d$ satisfying $\Pr(A,N\ge j)\ge\gamma/2$. It exists since $\Pr(A)>1-\gamma$. Then
$$
 \Pr(N>j)\le v+\Pr(A,N>j)<3\gamma/2.
$$
At the upper endpoint this uses $A\Rightarrow N\le K-d$. Truncate the primary reader at $j$, answering with a fair guess on unfinished paths. It loses at most half the probability of truncation. Its error is at most $e_*-\gamma/4$. In the clean simulation use one dummy depth if $j=0$, and if $j>n$ simulate after reading the whole survivor. The tape, centers and $\mathscr L^+$ are unchanged. AR1K applied to this **truncated** reader gives
$$
 \mathscr L^+/(2n)\ge c_{\gamma/4}f_n(j).
$$
On $A$ one has $b_f\ge(\beta-t)/(1-\beta t)=5/19$ for either sign product. On the subevent $A,N\ge j$ at most $K-d-j$ pilots remain. Frame MMSE decreases weakly with the number of pilots, by ignoring extra observations. SC2c therefore forces
$$
 J-R_c\ge \chi(5/19)^2(\gamma/2)\,\Delta(K-d-j).
$$
Combine with both bounds in SC2b and use $\max(b_1,b_2)\ge (b_1+b_2)/2$ for nonnegative charges. The same $j$ prices both the primary and the frame. Minimization gives the lower bound, even though the actual pilot budget can fluctuate from path to path.

**Proof, construction.** Take a minimizing integer $j$, use bank cap $\min(j,n)$, keep $d$ available for the panel and reserve $P=K-d-j$ for pilots. In the claimed small regime the primary construction of GX3 costs $r_{\rm pair}+O(\vartheta+f_n(j))$. Use the mixture in SC1, increasing the stop fraction from $w$ to
$$
 w'=w+\frac{u\,\Delta(P)}{(1-\Delta(P))(z^2-\beta^2)} .
$$
For small enough $\eta$ this is at most one. The new squared mean is $u/(1-\Delta(P))$, and reliability has only increased. Round the stop length up to $\lceil n w'\rceil$, achieving biases at least $z$ by the one-sided shell construction after GX4b. The rest are read at zero bias and need no calibration label. This use of the shell lemma is uniform since $w'\ge w>0$ and $z$ is fixed. The cost is $R_c+O(\Delta(P)+\ln(e n)/n)$. The two separate indices form one joint archive, the FW2 certificate is exact at every reached history and GX1 implements the protected response. The budget fits on every path. This proves SC2. $\square$


### SC3. Inverting the law and charging the edit radius

Write $k_s=s^{-1}\ln(1/s)$ and $P_g(a)=\min\{P\ge0:\Delta(P)\le a\}$ for a nonnegative integer pilot count. If the allowed rate is $r_{\rm pair}+R_c+s$ with $s\downarrow0$, SC2 implies, for positive comparison constants $c_i,C_i$ independent of the variable parameters,
$$
\begin{array}{ll}
 \text{necessary:}& H\ge d,\quad \vartheta\le C_1s,\quad
 n\ge c_1 k_s,\quad K\ge d+c_1 k_s+P_g(C_1s),\\
 \text{sufficient:}& H\ge d,\quad \vartheta\le c_2s,\quad
 n\ge\lceil C_2 k_s\rceil,\quad
 K\ge d+\lceil C_2 k_s\rceil+P_g(c_2s).
\end{array}\tag{SC3}
$$
The sufficient assertion uses the invariant symmetric statistic of SC2. Indeed invert $f_n$ as in FW7 and use the minimizing split in the necessary direction; conversely choose the indicated caps, taking the necessary rate safety factor for integer labels. The panel length $d$ may itself grow arbitrarily. For each fixed $h$, all panels with $d>h$ have the same uniform conditional laws on any selection of at most $h$ signs and the same $\delta=\Phi(3/5)$. Neither bounded-order observation laws nor that dependence budget provide a uniform sufficient lookahead, even if the port count is known. At fixed $\Gamma$ the circle cost is $P_g(s)\sim1/(2\Gamma s)$ by GX2, while for fixed finite $M$,
$$
 P_g(s)=\frac{\ln(1/s)-\tfrac12\ln\ln(1/s)+O_M(1)}
              {\Gamma\sin^2(\pi/M)}+O(1)
$$
by GX2a and integer rounding. These are frame-resource scales, not second-order expansions of the optimal total depth. The implicit integer minimization in SC2 applies also to moving $M,\Gamma$ where the separate fixed-parameter expressions are not uniform.

There is a further **explicit radius** version. Let $0\le\lambda=\min(1,\rho_{\rm edit}\sigma)\le1$ be the radius of an isotropic disk (two equal nonzero protected singular values $\sigma$ on the target plane). At an actual terminal posterior of magnitude $b_f$ for the sign, with all remaining pilots, the loss now includes $(b_f V-\lambda)_+^2$ in addition to $1-b_f^2 V^2$. Thus SC2c strengthens to
$$
 J\ \ge\ R_c+\chi E\!\left[
 b_f^2\Delta(K-N-d1_A)+(b_f V-\lambda)_+^2\right].
 \tag{SC3a}
$$
Here $V$ is from the hypothetical full remaining pilot record. Independence conditional on the old record gives the first term as before. In particular the **sum** of the two terms in the expectation, after multiplication by $\chi$ and averaging, is at least $\chi E(b_f-\lambda)_+^2$: pointwise $b^2(1-v^2)+(bv-\lambda)_+^2\ge(b-\lambda)_+^2$ for $0\le b,v\le1$, since the left is decreasing in $v$. For every fixed $\lambda<z$ this creates a strictly positive lower separation, possibly infeasibility, not just a weakened construction. Indeed $\lambda<1-\sqrt{1-u}$ is impossible by the pointwise loss floor; at equality, finitely many positive-noise Gaussian pilots still give $V<1$ almost surely. For $\lambda\ge z$ the two-sided order in SC2 survives without change of scale, including at equality. The next argument gives matching dependence near the transition.


### SC4. The four-way scaling with a changing edit cone

Within the ordered protocol, $K,H\ge d$, the sharpened law is
$$
 \boxed{\quad
 r^*_{\rm pool}(\lambda)-r_{\rm pair}(p,q)-R_c
 \ \asymp\
 \vartheta+(z-\lambda)_+^2+
 \min_{0\le j\le K-d}\{f_n(j)+\Delta(K-d-j)\}.
 \quad} \tag{SC4}
$$
As in SC2, the lower estimate holds throughout; the upper is for sufficiently small right side and a symmetric invariant MAP statistic. For the upper bound the disk must be realizable equivariantly with the stated per-record norm and protection, for instance the two-coordinate frozen-head construction of GX1. For the converse a pointwise disk bound suffices. Thus approaching the clean known-frame intercept at additional allowance $s$ requires $(z-\rho_{\rm edit}\sigma)_+=O(\sqrt{s})$, and a sufficiently small constant times $\sqrt s$ suffices together with the other sufficient conditions of SC3.

**Proof.** At the SC1 contact, let $b_0=(1-2\chi)/2>0$. The slack in SC1 on each stop is at least $b_0(m-z)^2$ by integrating the second derivative of its stop objective from its interior minimizer. Retain this in SC3a. The stop mass $v$ satisfies $x\le(1-v)t+v$, so $v\ge(x-t)/(1-t)=2w/3$. Hence
$$
\begin{aligned}
 J-R_c
 &\ge E[1_{A^c}\{b_0(m-z)^2+\chi(m-\lambda)_+^2\}]\\
 &\ge \tfrac{w}{3}\min(b_0,\chi)(z-\lambda)_+^2,
\end{aligned}
$$
since $(z-\lambda)_+\le|z-m|+(m-\lambda)_+$. Combine this lower bound with SC2 by taking half their sum. This step does not charge the same loss twice.

Conversely put $h_\lambda=(z-\lambda)_+^2$. Use the minimizing split of SC2 but increase the stop weight to
$$
 w''=w+\frac{\Delta(P)+h_\lambda}{z^2-\beta^2}.
$$
In the small regime this lies in $[w,1]$. At ideal stop bias $z$ and read zero (terminal magnitude $\beta$), the extra squared losses over a perfect frame and full disk are each at most $\Delta(P)+h_\lambda$, by $V\le1$. The chosen weight exactly compensates this bound in squared mean, and increases paid reliability. Rounding up the weight and bias as in SC2 cannot worsen either constraint: the clipped Bayes loss is decreasing in the posterior magnitude, and $z>\beta>t$. The incremental rate is $O(\Delta(P)+h_\lambda+\ln(e n)/n)$, proving the claim. $\square$

For example a Haar-pair Gaussian primary observation makes $\vartheta=\tfrac12 e^{-\gamma_s}$ by EQ2. A choice of read depth, frame accuracy or parameter scale alone cannot remove the other nonnegative terms. Conversely the sum, together with the panel and stopping threshold, suffices up to constants for a single archive. This assertion uses **the same sign posterior** for the paid calibration vote, editing and pricing frame information. It is not a claim for arbitrary protocols that reveal frame or panel data to the frozen service, and it does not reverse the universal counterexample ED0.



### SC5. Exact radius dependence in the known-frame limit

First keep SC1's fixed contact. The stopped weight is itself rigid near optimality. Write $v=\Pr(A^c)$, $s=r-r_{\rm pair}-R_c$, $a'=E a_f-x$, $g'=E b_f^2-u$ and
$$
 E_0=E[1_{A^c}(m-z)^2+1_A(g_1(m)-\beta^2)].
$$
Expanding the two gains gives
$$
 [(z-t)^2+\beta^2-t^2](v-w)=2za'+E_0-g'.
$$
The left coefficient is positive. Both $a'$ and $g'$ are nonnegative. The stop slack in SC4 bounds the first component of $E_0$, and on reads the slack in SC1 is at least $(1/2-\chi\kappa)m^2$ with $\kappa=(1-\beta^2)^2/(1-\beta^2t^2)$ as in GX4b. Thus $E_0+\alpha a'+\chi g'=O(s)$ and $v=w+O(s)$. This is stronger than the mass estimate used for the quantile.

**Exact ideal intercept.**

In the ideal known-frame, clean-bank, unrestricted-depth limit with a usable panel, let $R(\lambda)$ denote just the calibration charge. Write $C=x-t$, $A_z=(z^2-\beta^2)/(z-t)=7/10$ and
$$
 h_\lambda(b)=b^2-(b-\lambda)_+^2 .
$$
The edit requirement is $E h_\lambda(b_f)\ge u$. The menu may include withheld stops on the entire interval. For $\lambda\ge z$, $R(\lambda)=R_c$ by the SC1 support and the same feasible atoms. For $\beta\le\lambda\le z$, the exact result is
$$
 m=z+\frac{(z-\lambda)^2}{2\lambda-A_z},\qquad
 v=\frac{C}{m-t},\qquad
 R(\lambda)=v\Phi(m). \tag{SC5}
$$
Indeed $z\le m\le22/25$, $5w/6\le v\le w$, and $h_\lambda(m)-\beta^2=A_z(m-t)$. Thus stop at $m$ with mass $v$, and read at zero otherwise: both constraints bind. The supporting prices are
$$
 \chi_\lambda=\frac{(m-t)\Phi'(m)-\Phi(m)}{\lambda^2-2\lambda t+\beta^2},
 \qquad \alpha_\lambda=\Phi'(m)-2\lambda\chi_\lambda .
$$
The numerator is positive increasing and at $22/25$ less than $2\beta(\beta-t)$, so $0<\chi_\lambda<1$. Positivity of $\alpha_\lambda$ follows from $2\lambda\Phi(m)/(m-t)>A_z\Phi'(m)$: the left side exceeds $2\beta\cdot .9$ by the increasing ratio on $[z,22/25]$, and the right side is below $.7\cdot1.4$. The stop derivative is strictly convex on $[0,\lambda]$, negative at zero and nonpositive at $\lambda$, and is $\Phi'(b)-\Phi'(m)$ above $\lambda$. Thus the stop minimum is at $m$ including over withheld stops. The read benefit is at most $g_1(b)$ with equality at zero; $\chi_\lambda\kappa<1/2$. The two minima coincide by the price formula. This proves the claim, and expanding the displayed ratio gives
$$
 R(\lambda)=R_c+w\chi(z-\lambda)^2+O((z-\lambda)^3)
 \quad(\lambda\uparrow z),\qquad
 .00019363256374<w\chi<.00019363256375 .
$$
Thus a proposed linear penalty at the radius transition would be wrong even in the ideal experiment. This is **not** a leading finite-depth coefficient.

**Continuation to small radii.** For $0<\lambda\le\beta$, a tempting but false shortcut is that read at zero always gives the largest read benefit. In fact at read prior $b\in[0,t]$ the bonus over read at zero is
$$
 B_\lambda(b)=\frac{[(1-\beta\lambda)b-(\beta-\lambda)]_+^2}{2(1-\beta b)}
 \ \le\ k_\lambda b^2,\qquad
 k_\lambda=\frac{[1-\beta\lambda-(\beta-\lambda)/t]_+^2}{2(1-\beta t)}.
$$
This follows from $h_\lambda(q)=2\lambda q-\lambda^2+(\lambda-q)_+^2$ and $E b_f=\beta$ on reads. At $\lambda=\beta,b=t$ the bonus is strictly positive. One must control it with a price.

For completeness put $D_\lambda=(u+\lambda^2)/(2\lambda)-\beta$, let $m_\beta$ solve $(m_\beta-\beta)\Phi'(m_\beta)=\Phi(m_\beta)$, and set $D_c=C(m_\beta-\beta)/(m_\beta-t)$. The increasing tangent expression brackets $m_\beta$ in $(.927561975482,.927561975483)$. The following ideal-frame witness gives the minimum $v\Phi(m)$:

| Range | Stop bias $m$ | Stop mass $v$ |
|---|---|---|
| $D_\lambda\le D_c$ | $(C\beta-D_\lambda t)/(C-D_\lambda)$ | $C/(m-t)$ |
| $D_c\le D_\lambda\le m_\beta-\beta$ | $m_\beta$ | $D_\lambda/(m_\beta-\beta)$ |
| $m_\beta-\beta\le D_\lambda\le1-\beta$ | $\beta+D_\lambda$ | $1$ |
| $D_\lambda>1-\beta$ | infeasible | — |

To check it, $D_\lambda$ increases as $\lambda$ decreases, beginning at $C A_z/(2\beta)$ at $\beta$, giving $m=22/25$ there. In the first range $(m-\beta)/(m-t)=D_\lambda/C$ increases to the tangent ratio. Both constraints bind. In the second range the reliability is no smaller than required, and in the third the stop exceeds $x$. In all feasible cases $m>\beta$, so the stop benefit is linear and $v(m-\beta)=D_\lambda$ gives exact edit equality.

For the first range the prices are
$$
 \chi'=\frac{(m-t)\Phi'(m)-\Phi(m)}{2\lambda(\beta-t)},\qquad
 \alpha'=\Phi'(m)-2\lambda\chi'=
 \frac{\Phi(m)-(m-\beta)\Phi'(m)}{\beta-t}\ge0 .
$$
The same derivative argument as above supports the stop at $m$, and these prices make the read-zero and stop minima agree. Indeed $\chi'\le\Phi'(m_\beta)/(2\lambda)$ and $k_\lambda/\lambda\le k_\beta/\beta$: on its positive branch the numerator in $k_\lambda$ is the square of a positive affine function with negative intercept. Hence $\chi'k_\lambda\le \Phi'(m_\beta)k_\beta/(2\beta)<1/2$, controlling the read bonus. At $m_\beta$, $\alpha'=0$ and the same support proves the second range. In the third use $\alpha'=0$, $\chi'=\Phi'(m)/(2\lambda)$. At fixed $\lambda$ every read benefit is below $h_\lambda(m_\beta)$ since $k_\lambda t^2<2\lambda(m_\beta-\beta)$. Increasing the contact from $m_\beta$ to $m$ lowers its tangent at every such smaller benefit (the derivative of the priced tangent there has sign of the benefit difference). Thus no read is below the new support. At $m=1$ exact stops are forced. For $\lambda=0$ the positive required benefit is impossible. The full-menu witnesses use only read at zero and stops strictly above $t$, compatible with FW6 or its one-sided variant. The proof concerns ideal known frame only, not attainment of endpoint equality at any finite positive-noise pilot count.


### SC6. Joint limit with vanishing conditional dependence

How much can a hidden interaction of size $\delta$ actually cost **in label rate**? There are two ways to handle the panel: buy enough depth to complete it, or encode a stronger vote and grant it no capacity. In this family their competition can be resolved uniformly even as the conditional dependence vanishes. This is an order result with simultaneous limits, not a fixed-parameter estimate whose constants can silently depend on the panel strength.

Use the ordered SC1 protocol, including its possibility of withholding the panel. Keep $\gamma=1/100$ and $w=1/1024$, but now set, for $0<\beta\le1/10$,
$$
 \delta=\Phi(\beta),\qquad t=3\beta/5,\qquad z=4\beta/3,
 \quad x=t+w(z-t),\quad u=\beta^2+w(z^2-\beta^2),\quad R_c=w\Phi(z).
$$
Set $D=(1-x)/2,\ T=1-u$ as before. The protected price per panel sign is $(\beta-t)/(2d)$ and the information prices are FW2's. Keep the noncritical endpoints in SC2's common neighborhood. Define
$$
 \mathcal B_n^\delta(K,H)=
 \begin{cases}
 \displaystyle\min_{0\le j\le K-d}\{f_n(j)+\delta\,\Delta(K-d-j)\},
       &K,H\ge d,\\
 +\infty,&\text{otherwise}.
 \end{cases}
$$
For $0\le\lambda=\min(1,\rho_{\rm edit}\sigma)\le1$ put
$$
 \mathcal S=\vartheta+f_n(K)+(z-\lambda)_+^2+
              \min\{\delta,\mathcal B_n^\delta(K,H)\}.
$$
There exist absolute $c,C,\eta>0$ (in the fixed primary neighborhood) such that
$$
 \boxed{\quad
 c\mathcal S\le r^*_{\rm pool}(\lambda)-r_{\rm pair}(p,q)-R_c
       \le C\mathcal S .
 \quad}\tag{SC6}
$$
The lower bound holds without further restriction. The upper bound assumes a realizable protected disk, symmetric invariant primary MAP as in SC4, $\vartheta+f_n(K)\le\eta$, $\lambda\ge\beta$, and $\Delta(\lceil K/2\rceil)\le1/8$. The last condition ensures sufficient frame accuracy for the strategy omitting the panel. If $\mathcal B_n^\delta\le\delta/64$ the panel construction below does not require that last condition. The comparison constants are independent of $\beta,d,K,H,n,\Gamma$ and the group order. The clean, known-frame **additional** rate relative to the protected-only service is
$$
 \epsilon_c=w[\Phi(z)-(z-t)\operatorname{atanh} x_t]>0,\qquad
 \lim_{\beta\downarrow0}\epsilon_c/\delta=4w/225 .
 \tag{SC6a}
$$
Here the ideal radius for defining $\epsilon_c$ is at least $z$. In particular a positive cushion at every nonzero panel strength need not stay positive uniformly as $\delta$ tends to zero.

**Proof, contacts with uniform constants.** For $0\le v<1$,
$$
 v\le\Phi'(v)\le v/(1-v^2),\qquad
 v^2/2\le\Phi(v)\le v^2/[2(1-v^2)] .
$$
These follow by integrating $\Phi''$. At $v=\beta$ the FW7b tangent expression is negative by $2/(5\cdot .99)<1/2$. At $z$ it is positive; in fact the coefficients in GX4's common support formula satisfy
$$
 1/20<\chi<1/10,\qquad \alpha>\beta .
$$
Indeed its denominator is $(53/45)\beta^2$ and its numerator divided by $\beta^2$ is between $44/45-200/221$ and $220/221-8/9$, using $z^2\le4/225$. The stop slack is at least $(1-2\chi)(m-z)^2/2$, and the read minimum is still at zero since $\kappa\le1$ for $t<\beta$. Thus SC1 holds throughout. We have $x<\beta<x_t<z$, so FW7b gives the exact positive increment shown above. Expanding the tangent equation with $\beta<x_t<4\beta/3$ gives $x_t=2t+O(\beta^3)$ by $\Phi(v)=v^2/2+O(v^4)$ and $\Phi'(v)=v+O(v^3)$. The numerator in brackets in SC6a is $(z-2t)^2/2+O(\beta^4)$, giving the stated limit since $\delta\sim\beta^2/2$.


**Proof, lower bound.** Write $s=r-r_{\rm pair}-R_c$. SC2b and the support proof give $s\gtrsim\vartheta+f_n(K)$ by applying AR1K to the untruncated deployed reader. If $s\ge\beta^2/1200$ this suffices after reducing the lower constant, because $(z-\lambda)_+^2+\delta=O(\beta^2)$. Otherwise
$$
 J\le R_c+s<\gamma\Phi(t)\le\beta^2 ,
$$
since $\gamma\Phi(t)-R_c\ge[.01(9/50)-w(200/221)]\beta^2>\beta^2/1200$. The stop mass $v$ is below $\gamma$ by the Jensen bound of SC2. In particular $K,H\ge d$. To control the radius **uniformly**, the older estimate $(x-t)/(1-t)$ alone would vanish. Instead
$$
 w^2(z-t)^2\le (E[1_{A^c}m])^2\le v E m^2\le2vJ,
$$
so $v\ge w^2(11/15)^2/2$ independently of $\beta$. SC4's stop slack therefore gives $s\gtrsim(z-\lambda)_+^2$. Apply SC2's same quantile argument with the new terminal bound $b_f\ge(\beta-t)/(1-\beta t)\ge2\beta/5$ on every read. Now $s\gtrsim f_n(j)+\beta^2\Delta(K-d-j)$ at the selected integer, which dominates a constant times $\mathcal B_n^\delta$ since $\delta\le50\beta^2/99$. Combining by a fixed fraction of the sum proves the lower estimate. In particular this argument never lets the constants of a fixed-parameter rounding lemma diverge in the small-correlation limit.

**Proof, upper bound.** If $\mathcal B_n^\delta\le\delta/64$, use its minimizing split, $P=K-d-j$. Then $\Delta(P)\le1/64$ and $f_n(j)\le\delta/64$. As usual the bank construction applies for sufficiently large effective depth. Increase the stop weight to
$$
 w^+=w+\frac{z^2\Delta(P)+(z-\lambda)_+^2}{z^2-\beta^2}
 \ \le\ w+5/28<1 .
$$
At both intended bias magnitudes $b=z,\beta$ the extra loss is at most $z^2\Delta(P)+(z-\lambda)_+^2$, so this increase suffices. The extra rate $(w^+-w)\Phi(z)$ is $O(\delta\Delta(P)+(z-\lambda)_+^2)$. Assign $\lceil nw^+\rceil$ stop positions and round toward higher bias as in GX4b. This block has length at least $nw$, and the mismatch proportions stay uniformly inside $(0,1)$, even when $z\downarrow0$. Balanced conditional counts guarantee all stop biases at least $z>t$; the zero-bias read positions are exactly unencoded. Costs only improve. The overhead is uniformly $O(\ln(e n)/n)$. If the effective bank depth is below the fixed construction cutoff, store both raw MAP words exactly instead. Their errors are feasible for small $\vartheta$, and the extra constant cost is absorbed by $f_n(j)$ on that bounded range. This proves the desired rate upper bound for the first case, since $\min(\delta,\mathcal B_n^\delta)=\mathcal B_n^\delta$.

Otherwise grant zero panel capacity, take $\lfloor K/2\rfloor$ for the primary and $\lceil K/2\rceil$ for pilots. Freeze all calibration positions as stops with biases at least $z$ by the same shell code. The paid reliability is at least $z>x$ and the squared gain relative to loss one is at least
$$
 z^2(1-1/8)-(z-\beta)^2=(13/9)\beta^2>u .
$$
The calibration rate is at most $\Phi(z)+O(\ln(e n)/n)=O(\delta+f_n(K))$. Here $f_n(\lfloor K/2\rfloor)=O(f_n(K))$ and taking $\eta$ sufficiently small ensures primary applicability. Since the minimum term in $\mathcal S$ is at least $\delta/64$, this proves the remaining upper bound. In this branch stopping is sound because the assigned capacity is zero, **not** because a blind test proved the whole panel worthless. $\square$


### SC7. Full feasible range, including very weak frames and very short edit radii

Use either SC6's moving contacts or the fixed contact of SC1. In both cases take $\delta=\Phi(\beta)$, $z=4\beta/3$ and $\mathcal S$ from SC6 at the indicated parameters. The constants cover the union of these regimes. Put $V_P=|E(g\mid\text{first }P\text{ pilots})|$,
$$
 A_P=E V_P^2=1-\Delta(P),\qquad
 h_\lambda(b)=b^2-(b-\lambda)_+^2 \quad (b\ge0).
$$
The following conditions are necessary and, with a symmetric invariant MAP and a realizable disk, **sufficient for feasibility at some finite rate**:
$$
 \boxed{\qquad\vartheta\le q,\qquad E h_\lambda(V_K)\ge u.\qquad} \tag{SC7}
$$
Indeed even revealing all raw cells cannot beat their MAP error. Even revealing the true sign and all $K$ pilots cannot improve the second test. For sufficiency store both entire MAP words and the calibration word, withhold the panel and use all $K$ pilots. This costs $3\ln2$ and no bank reads. Here $q\le b+\tau$ and $q\le p$. Both the literal stopping constraint and non-regression are respected. The exact test uses the **expectation of the clipped gain**, not clipping at a root-mean-square amplitude.

On SC7, $A_K>0,\lambda>0$. Define
$$
 a_K=\frac{1}{\sqrt{A_K}}
 \begin{cases}
 \sqrt{u}, & \lambda\ge\sqrt{u},\\
 (u+\lambda^2)/(2\lambda), & \lambda<\sqrt{u}.
 \end{cases}
$$
Then with the same primary neighborhood as SC6,
$$
 \boxed{\quad
 r^*_{\rm pool}(\lambda)-r_{\rm pair}-R_c
 \ \asymp\ \mathcal S+(a_K^2-z^2)_+ .
 \quad}\tag{SC7a}
$$
The lower bound needs neither symmetry nor realization of the disk. The upper bound uses both but no smallness restriction on the right side. At the fixed contact the SC6 lower order for $\mathcal S$ follows already from SC2–SC4: $\delta$ is then a positive constant and the no-panel separation is fixed. In SC6's small-error upper regime the new term vanishes: $A_K\ge7/8$ and $a_K^2\le(8/7)(1+7w/18)^2\beta^2<z^2$. The same conclusion holds if $\Delta(P)\le1/64$ for some $P\le K$ and $\lambda\ge\beta$.

**Proof of the additional lower bound.** The gain $h_\lambda$ is increasing and convex and $y\mapsto h_\lambda(\sqrt y)$ is increasing and concave, directly by its two pieces. Provide all $K$ pilots, independent of the pre-pilot sign bias $b_f$. Thus
$$
 u\le E h_\lambda(b_f V_K)\le h_\lambda\left(\sqrt{A_K E b_f^2}\right),
 \qquad a_K^2\le E b_f^2\le\beta^2+ E m^2\le\beta^2+2J .
$$
Here $g_1(m)-\beta^2\le m^2$, by GX4. Since $\Phi(z)\le z^2/[2(1-z^2)]\le25 z^2/18$,
$R_c\le (z^2-\beta^2)/2$. Hence $s=r-r_{\rm pair}-R_c\ge(a_K^2-z^2)/2$. Combine with the previous lower bound. Notice that $a_K\le1$ is implied by feasibility, not asserted to be sufficient for it.

**Why the last term matters.** Take clean banks, $K=n\to\infty$ with $f_n(K)=o(\beta^2)$, $H=0$, $d=2$, $\beta\downarrow0$. If $\lambda=\beta^2$ and $\Delta(\lceil K/2\rceil)\le1/8$, then $E h_\lambda(V_K)\ge (7/4)\beta^2-\beta^4>u$ since $E V_K\ge A_K$. Yet $a_K>1/2$. Alternatively take $\lambda=1$, $K\Gamma=2u$: then $u<2u/(1+2u)\le A_K\le4u$ and $a_K\ge1/2$. Both systems are feasible but require order-one additional rate even though $\mathcal S=O(\beta^2)$.

**Pilot comparison.** For $P=\lceil K/2\rceil$,
$$
 \frac{K\Gamma}{1+K\Gamma}\le A_K\le \min(1,2K\Gamma),\qquad
 E V_P\ge\frac16\sqrt{A_K}. \tag{SC7b}
$$
The first inequality follows from $E[g\overline U]=\sqrt{K\Gamma}$ and Cauchy–Schwarz with $E[g\mid U]$. For the second, at each output orient a real projection along $Q_g$ and randomize to a sign of conditional mean equal to that projection of $g$. Under the uniform prior this sign is fair, while under the posterior its mean is $V_K$. Data processing bounds the posterior-to-prior KL below by $\Phi(V_K)\ge V_K^2/2$. Averaging gives $A_K\le2I(g;U)\le2K\Gamma$, the last inequality by comparing the translated complex Gaussian to the unshifted noise density and dropping output KL.

For the last inequality write $X=\operatorname{Re}g$ and $S=P\Gamma$. The sign of the real part of the normalized pilot sum has conditional mean $\operatorname{erf}(\sqrt S X)$, as real noise variance is $1/2$. Hence
$$
 E V_P\ge E[X\operatorname{erf}(\sqrt S X)]
 \ge \operatorname{erf}(1)\min(1,\sqrt S) E X^2
 \ge \tfrac13\min(1,\sqrt S).
$$
Use oddness, monotonicity and positive-half concavity, $\operatorname{erf}(1)>2/3$ by integrating $e^{-t^2}\ge1-t^2$ and $\pi<4$, and $E X^2\ge1/2$ for all listed groups. Since $K\le2P$, this implies SC7b.

**Construction.** If $\vartheta+f_n(K)$ exceeds a fixed sufficiently small threshold, use the exact construction of SC7; its cost is absorbed. If $\lambda\ge\beta$ and $\mathcal B_n^\delta\le\delta/64$, use SC6's panel construction. Otherwise either the radius term is at least $\beta^2/9$ or the minimum term is at least $\delta/64\ge\beta^2/128$. Thus $a_K^2\le z^2+(a_K^2-z^2)_+$ is bounded by a constant times the new right side. For $a_K>3/20$ use SC7 again.

In the remaining case use the usual small-error bank construction at $\lfloor K/2\rfloor$, no panel and $P=\lceil K/2\rceil$ pilots. Set every stop bias to at least $m=6a_K\le9/10$ with the uniform one-sided shells. Reliability holds since $a_K\ge\sqrt u>\beta>x$, and by convexity and SC7b,
$$
 E h_\lambda(m V_P)\ge h_\lambda(m E V_P)
 \ge h_\lambda(a_K\sqrt{A_K})=u.
$$
The calibration rate is $O(m^2+\ln(en)/n)$ by bounded curvature on $[0,9/10]$ and the shell bound, while halving the primary budget changes $f_n$ by at most a constant factor. This proves SC7a. More generally this **no-panel** construction works at additional rate $O(\vartheta+f_n(K)+a_K^2)$ on SC7, without requiring any specific value of the minimum. The cheap panel construction above also works for the fixed contact since $z/\beta=4/3$, $t<\beta$ and $\Phi(z)=O(\beta^2)$ in both regimes. The frame comparison uses the specified Gaussian experiment, not a claim for arbitrary pilot channels.
