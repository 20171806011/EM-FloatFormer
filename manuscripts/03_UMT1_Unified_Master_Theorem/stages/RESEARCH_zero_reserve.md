## Theorem III-H. Interleaving through the entire deployment-reserve transition

The gain from screening in FI1 is **not free at the bank endpoint**. Here we allow the deployment constraint to move all the way to the full-survivor requirement. At zero reserve the ordered law returns, even for completely interleaved observations. In between, it is a lower partial expectation of the *posterior frame variance* that determines the tradeoff. Taking a constant fraction of the available reserve in a tail estimate is delicate: the equivalence below holds for the optimized resource expression, not necessarily at a fixed split.

### ZR1. The all-reserve law

Use FI1's interleaving experiment (including its upper and lower policy classes), but replace its bank constraints by
$$
 p=a+\xi,\qquad q=b+\min(\xi,\tau),\qquad
 D_0\le p,\quad D_n\le q,\quad D_{\rm dec}\le b+\tau=q+h,\qquad
 h=(\tau-\xi)_+ .
$$
As before, both endpoints are imposed **without** the extra signals. Here $h$ denotes the deployment error reserve, not entropy. Take $0\le\tau\le\delta_*-1/100$ and $0\le\xi<.005$ in the same small common reference neighborhoods as in SC2. The proof uses $q<.068$ and $e_*-.01-q>.025$ from AR1. In particular $0\le h<1/20$. Use either of the following contacts, writing $k$ for a power, not a probe count:

* $k=1$: either regime in SC7, with $U=u$, $R_{\rm ref}=R_c$, $C_1=(z-\lambda)_+^2$;
* $k=2$: either tangent regime of QC1, with $U=u+\eta$, $R_{\rm ref}=R_0$, $C_2=[\eta+(z-\lambda)_+^2]^2/\beta^2$.

Thus the two targets are paid reliability $\ge x$ and squared gain $\ge U$, with $\delta=\Phi(\beta)$ throughout. Feasibility at finite rate is given by SC7 with $U$ in place of $u$, and $a_K$ uses that substitution too. The realization assumptions are the same as there. For $P\ge0$ write $R_P=1-V_P^2$ for the posterior variance of the frame after $P$ pilots, $\Delta(P)=E R_P$ and
$$
 \mathcal T_h(P)=\mathfrak T_{1-h}(R_P)
 =\min_{0\le B\le1,\ E B=1-h}E[B R_P]
$$
as in PL1. Set $L=K-d$. When $K,H\ge d$ put
$$
 \mathcal B_h=\min_{0\le j\le L}
 \left\{f_n(j)+\delta\left[\Delta(L)+\mathcal T_h(L-j)\right]^k\right\},
 \qquad f_n(j)=\ln(e j_n)/j_n,\quad j_n=\min(n,\max(1,j)).
$$
The minimum is over integers; put $\mathcal B_h=+\infty$ when either prerequisite fails. On the feasible domain the infimal rate satisfies
$$
 \boxed{\quad
 r^*_{\rm int}-r_{\rm pair}(p,q)-R_{\rm ref}
 \ \asymp\
 \vartheta+f_n(K)+(a_K^2-z^2)_++C_k+\min\{\delta,\mathcal B_h\}.
 \quad}\tag{ZR1}
$$
The constants are uniform also in $h$. As in FI1 the lower bound does not require the realizability hypotheses on the protected disk and invariant symmetric MAP statistic; the upper bound uses both. The bank margin argument in ZR3 uses a **single** panel of correlation $\beta\le3/5$, not repeated independent purchases of its informative output.

At $h=0$, $\mathcal T_0(P)=\Delta(P)$, so ZR1 has the ordered rate of SC7a or QC3 up to constants. If $h$ is bounded below by a positive constant the **uncapped** scheduling term $\mathcal B_h$ is comparable to $f_n(L)+\delta\Delta(L)^k$ with constants allowed to depend on that bound. Both assertions concern $K,H\ge d$. ZR2 gives a direct Gaussian expression, including for $h\to0$, and ZR5 gives an explicit changing-order example.

### ZR2. Gaussian trimming at a moving probability

Let $Q(v)=\int_v^\infty e^{-y^2}\,dy/\sqrt\pi$, let $z_r=Q^{-1}(r)$ for $0<r<1$ and $z_0=+\infty$. Thus $Q$ uses variance $1/2$. Use $Y(a,z)=a+(a-z)_+$, with $Y(a,\infty)=a$. In this section $a$ is a local signal scale. For finite $C_M$ set $\kappa=\sin(\pi/M)$ and $a=\kappa\sqrt{P\Gamma}$. For every $0\le r\le1/8$,
$$
 \mathcal T_r(P)\ \gtrsim\ \kappa^2 Q(Y(a,z_{2r})),\qquad
 \mathcal T_r(P)\ \lesssim\ \kappa^2 Q(Y(a,z_{r/2}))\quad(a\ge1).
 \tag{ZR2}
$$
Only the second bound requires $a\ge1$.

**Proof of the lower cut.** Select the $1-r$ lowest variances, randomizing ties, and report the posterior mean. Both the selection probability and the unnormalized selected risk are constant under changing the true frame, by equivariance. Restrict to two adjacent frames with equal probabilities, and classify by the nearer of the two centers on selection. A mistake costs at least $\kappa^2$ in squared error, so it suffices to lower-bound the probability of a selected mistake. For $P=0$ the bound is immediate. Otherwise the axis of their mean difference, centered at the midpoint, has laws $N(\pm a,1/2)$. The likelihood ratio is the exponential of $4a$ times this coordinate, so neither other data in the pilot sequence nor independent coins improve upon selecting the largest absolute coordinates and using their signs. Indeed at a given coordinate the conditional classification loss is minimized by its sign and decreases with the absolute coordinate; apply the threshold argument of PL1. The optimal discarded central interval $(-b',b')$ has
$$
 Q(a-b')-Q(a+b')=r,\qquad
 \Pr(\text{selected mistake})=Q(a+b').
$$
For $a\le1$, $Q(a-b')\le5/8<Q(-1)$ implies $Q(a+b')\ge Q(3)$. For $a\ge1$ and $r\ge Q(a)$ we have $Q(a-b')\le2r$, so $b'\le a-z_{2r}$. Otherwise $Q(a-b')<2Q(a)<1/2$, using $Q(a)\le e^{-a^2}/2$ by shifting the tail. Thus $b'\le a$ and integrating the shifted density gives $Q(a-b')\ge e^{2ab'-b'^2}Q(a)$, so $ab'\le\ln2$. The tail estimates of GX2, namely $Q(y)\asymp e^{-y^2}/(1+y)$ on $y\ge0$, now give $Q(a+b')\gtrsim Q(a)$. This proves the lower bound, including $r=0$.

**Proof of the upper cut.** At $a\ge1$, accept the nearest root when its log likelihood exceeds that of every rival by at least $4v$, with $v=a(a-z_{r/2})_+$. Work at true root one, with normalized sum $\sqrt{P\Gamma}+X+iY_0$ and independent real noises of density $e^{-y^2}/\sqrt\pi$. Put $s_j=\sin(j\pi/M)$ and $r_j=s_j/\kappa$ for $1\le j<M$. The true-minus-rival log likelihood divided by four is
$$
 a^2r_j^2+a r_j(s_jX-\cos(j\pi/M)Y_0)
 \ \ge\ r_j^2[a^2+a(\kappa X-\cos(\pi/M)|Y_0|)].
$$
When $v>0$, $\kappa X-\cos(\pi/M)|Y_0|\ge-z_{r/2}$ suffices for acceptance and has probability at least $1-r$ by a two-tail union bound. At $v=0$ accept always. On acceptance a wrong decision for root $j$ requires the displayed likelihood difference to be at most $-v$. The unnormalized selected squared error, and thus $\mathcal T_r(P)$ by using the better posterior report and discarding extra mass, is bounded above by
$$
 8\kappa^2\sum_{j=1}^{\lfloor M/2\rfloor}r_j^2 Q\big(a r_j+v/(a r_j)\big).
$$
For $t=v/a^2\in[0,1]$ the difference of the squared arguments from $(a+v/a)^2$ is $a^2(r_j^2-1)(1-t^2/r_j^2)\ge(r_j-1/r_j)^2$. For $y\ge x\ge0$, shifting gives $Q(y)\le e^{x^2-y^2}Q(x)$. Since $2j/\pi\le r_j\le j$, the resulting series after division by $Q(a+v/a)$ is uniformly bounded, proving ZR2.

**Absorbing probability factors by changing depth.** Define the surrogate $\mathcal D_r(P)=\kappa^2Q(Y(a,z_r))$ for finite groups at $a\ge1$, and $\mathcal D_r(P)=\Delta(P)$ otherwise, including on the circle. With either choice $W,W'\in\{\mathcal T,\mathcal D\}$, $P=L-j$, $P'=L-\lfloor j/2\rfloor$, one has
$$
 W'_{r'}(P')\ \lesssim\ \Delta(L)+W_r(P)
 \qquad (0\le r,r'\le1/8,\ r\le40r'). \tag{ZR2a}
$$
For the circle use $P'\ge L/2$ and GX2. For finite groups put $A=\kappa\sqrt{L\Gamma}$, $a'=\kappa\sqrt{P'\Gamma}$. For $A\le2$, $W'_{r'}(P')\lesssim\Delta(P')\lesssim\Delta(L)$ by GX2a: at squared scales up to four the frame loss is comparable to $1/(1+P\Gamma)$ at the corresponding count. At $A>2$, $a'\ge A/\sqrt2>1$. The lower cut in ZR2 holds for $\mathcal D_r$ too, by GX2a and $z_{2r}\le z_r$. Its upper cut at $a'\ge1$ likewise applies. It remains to compare $Q(Y(a',z_{r'/2}))$ with $Q(\min(A,Y(a,z_{2r})))$. For $r=0$ or $r'\ge4r$, monotonicity suffices. Otherwise write $z_1=z_{r'/2}>z_0'=z_{2r}>0$. If $2a'-z_1\ge A$ we are done. In the other case $z_1>(\sqrt2-1)A$, and
$$
 z_1-z_0'\le\frac{\ln(4r/r')}{z_1+z_0'}\lesssim1/A
$$
by the shifted tail inequality. The new argument is at least the old minimum minus $O(1/A)$, since $Y$ is increasing in its first argument and 1-Lipschitz in its second. The tail comparison follows from GX2's bounds because the old minimum is at most $A$. This proves ZR2a.

Replacing $\mathcal T_h$ by $\mathcal D_h$ in ZR1 therefore gives the same order: apply ZR2a in each direction, noting $f_n(\lfloor j/2\rfloor)\le3f_n(j)$. If $h\ge h_0>0$, then $\mathcal T_h(\lceil3L/4\rceil)\lesssim_{h_0}\Delta(L)$. For $A$ larger than a constant depending on $h_0$ this follows from the upper cut since $2\sqrt{3/4}\,A-z_{h_0/2}\ge A$; on bounded scales or the circle use GX2 as above. Taking $j=\lfloor L/4\rfloor$ proves the asserted fixed-reserve simplification, the reverse inequality following directly. $\square$

### ZR3. Why a full pilot path cannot buy an uncharged bank advantage

Let $s=r_{\rm lab}-r_{\rm pair}(p,q)-R_{\rm ref}$ for a feasible interleaved code. Use FI2's background with the independent raw-cell simulation table, exposed **only** for bank comparisons. The auxiliary sign bias $m$ is still conditioned on both original raw banks and the archive as in FI2. Write $\mathcal A$ for completion of the panel, $N$ for the number of bank probes, $P$ for the actual pilot count, and $b'$ for the enlarged terminal absolute sign bias. Write $g_+$ for the enlarged mean squared sign bias minus $u$ at either contact (not minus $U$). Use $E_2=E(m-z1_{\mathcal A^c})^2$.

Here are the estimates from FI2 and QC3 used in this proof. Their entropy, sensor and contact calculations are unchanged at these $p,q$: they use the **two original endpoints**, not an assumption about deployment headroom. In particular, retaining the nonnegative endpoint terms of FW4,
$$
 s\ \ge\
 \frac{\mathscr L^+}{2n}
 +\ln((1-q)/q)(q-D_n^+)+E_2/32 .
 \tag{ZR3}
$$
Indeed $H(M|S,T',R)\ge nJ_*$ with latent banks $S$ and independent simulation table $T'$ as in FI2. Substitute this charge in the FW4 entropy identity at the exposed background, and use $J_*-R_{\rm ref}\ge E_2/32$ by FI2a or QC3a. The other cuts give
$$
 s\gtrsim\vartheta+(a_K^2-z^2)_+,\qquad
 g_+\ge E[(b')^2 R_P],\qquad
 g_+\ge U-u+E(b'-\lambda)_+^2 .
$$
For $k=1$, $g_+\le20s$ by FI2b; for $k=2$, $g_+\lesssim\beta\sqrt{s}+s$ by QC3b. The latter bound is **not** $O(s)$ in general.

Generate all $K$ potential pilots in advance and denote their whole observation sequence by $\Pi$. It is independent of the bank, question, label, calibration, panel and reader tapes. For almost every fixed $\Pi=\pi$ put $D(\pi)=\Pr(\text{deployed bank mistake}\mid\Pi=\pi)$. We claim
$$
 D(\pi)\ge q-16s,\qquad
 \Pr\{D(\Pi)>e_*-.01\}\le40(h+16s).
 \tag{ZR3a}
$$
Fixing the pilots does not reweight the law of any of the other variables just listed. Give a bank oracle the exposed background, full latent survivor, question and entire panel. With fixed pilots these data simulate the deployed bank predictor, including any adaptive use of the informative panel product. **Before the panel**, let $e$ be the full-survivor posterior bit error on this background. Then $E e=D_n^+$, and
$$
 E d(e\Vert q)\le\mathscr L^+/(2n)\le s
$$
by the conditional product-reference chain rule applied to individual bits about the full-survivor centers. Here $d$ denotes binary KL. Conditional on the bit and the oracle data before the panel, every panel word has probability between $(1-\beta)2^{-d}$ and $(1+\beta)2^{-d}$ by averaging FW1 over the remaining calibration uncertainty. The two bit likelihoods thus have ratio at most four on supported states. At $e\le1/5$ the old answer remains optimal for every panel word, including ties; a certain bit needs no comparison. Hence even the full panel improves the mean by at most
$$
 \tfrac12\Pr(e>1/5)
 \le\frac{s}{4(1/5-.068)^2}<15s
$$
for $s>0$, with zero bound at zero. Also $D_n^+\ge q-s$ by ZR3. This proves the first bound in ZR3a, and the second follows by Markov on $D(\Pi)-q+16s$ since $E D(\Pi)\le q+h$ and $e_*-.01-q>.025$. A total-variation comparison alone could lose the order here. The full-survivor margins and the bounded informative likelihood are what give a **linear** exception budget.

### ZR4. Matching converse and construction

**Converse.** The feasibility tests follow by the same extra disclosures as in SC7; its full-information code also works here. Suppose first that $s\ge c\beta^2$ for some sufficiently small fixed $c>0$. The terms $C_k$ and $\min(\delta,\mathcal B_h)$ are $O(\beta^2)$ in both contact regimes. For $s\gtrsim f_n(K)$, if $\beta>.01$ this is automatic up to a fixed constant. Otherwise replace the panel by fresh independent signs, costing at most $\beta E m/2\le.005$ in mean bank error by FI2. The untruncated simulator, with pilots supplied by independent coins, has error at most $e_*-.005$. AR1K at gap $.01/4$ and the same exposed background gives the bound, with depth clamped to $[1,n]$. This completes this case.

Take $s<c\beta^2$ from now on. Reducing $c$ as necessary, FI2c or QC3's reliability calculation gives
$$
 w/2<\Pr(\mathcal A^c)<2w,\qquad E m<.002,\qquad\Pr(m>t)<.003 .
$$
Indeed $E m\le2wz+\sqrt{32s}$ and $\Pr(m>t)\le2w+32s/t^2$. Hence $K,H\ge d$. On noncompletion $b'=m$; thus $(w/2)(z-\lambda)_+^2\le2E_2+2g_+$ and $s\gtrsim C_k$ by the contact-specific bounds in ZR3. Also
$$
 \Pr(\mathcal A^c,m\le t)\le32s/(z-t)^2\lesssim s/\beta^2,\qquad
 g_+/\beta^2\lesssim (s/\beta^2)^{1/k}
$$
since $z-t\ge13\beta/30$.

Truncate the deployed bank simulator on requesting more than $L$ bank probes, guessing fairly there. This loses at most $\Pr(\mathcal A^c)/2<w$ in mean error since a path exceeding that depth cannot complete. Now replace the panel by fresh independent signs, costing at most $\beta E m/2<.0006$. AR1K yields $s\ge c_* f_n(L)$ with $c_*$ the AR1K constant at gap $.01/4$. Take the **least** integer $j\in[1,\min(n,L)]$ with $s\ge c_* f_n(j)$. By reducing $c$, both effective depths exceed one (the AR1K argument uses a dummy depth one if $L=0$), so $j$ exists and $j\ge2$.

On **each** pilot path outside the exceptional set of ZR3a, up to null sets,
$$
 \Pr(N\ge j\mid\Pi=\pi)\ \ge\ .01 .
$$
Otherwise cut before probe $j$, guessing fairly on truncation, and replace the panel by independent signs. The replacement bound is still $\beta E m/2<.0006$ at this fixed pilot path: the raw banks, label, latent simulator, calibration and panel have not been tilted. In particular the conditional panel law given the whole raw banks, label, question and even the latent simulator uses the same $m$; the reader does not know the panel product in advance. The bank error is now at most $e_*-.01+.005+.0006<e_*-.01/4$. The fixed pilot path can be built into the tree, the fresh simulated signs and reader coins are independent, and each raw probe is simulated with one latent survivor probe. This contradicts AR1K at $j-1$ by the choice of $j$. The argument conditions on potential pilot observations, **not** on the selected pilot count.

On the event $F=\{\mathcal A,N\ge j,m\le t\}$ we have $P\le L-j$ and $b'\ge(\beta-t)/(1-\beta t)\ge\beta/3$ by FW2. More generally if $F'$ is any of the events $F$ or $\{\mathcal A,m\le t\}$, with pilot limits $l=L-j$ or $l=L$ respectively,
$$
 g_+\ge(\beta^2/9)E[1_{F'}R_P]\ge(\beta^2/9)E[1_{F'}R_l].
$$
Indeed condition on the independent nonpilot primitives (bank, source signs, panel and tapes), including unused panel replies and the reader tape, not the latent frame or its target. The event $F'\cap\{P=p'\}$ is then measurable using just the pilot prefix of length $p'$. For $p'\le l$, the conditional expected posterior variance at $l$ is at most $R_{p'}$ by Jensen. Sum over $p'$, and then remove the conditioning. This step does not regard the events as independent of the pilots.

With the second event, independence of $m$ and $\Pi$, and the noncompletion bound at $m\le t$, we get
$$
 .997\,\Delta(L)\le9g_+/\beta^2+O(s/\beta^2).
$$
With $F$, use the depth probability just proved and subtract $\Pr(m>t\mid\Pi)=\Pr(m>t)<.003$ on good pilot paths. Since $0\le R_{L-j}\le1$, this yields
$$
 .007\,E[1_{\{D(\Pi)\le e_*-.01\}}R_{L-j}]
 \ \le\ 9g_+/\beta^2+O(s/\beta^2).
$$
If $h\le1/320$, the left expectation without its coefficient is at least $\mathcal T_{40h}(L-j)-640s$ by ZR3a: enlarge the good subset to mass $1-40h$ if needed, with a randomized fraction costing at most the missing mass, or discard extra mass. Selection using future observations cannot improve the lower partial expectation of the prefix variable itself. Consequently
$$
 \Delta(L)+\mathcal T_{40h}(L-j)\lesssim (s/\beta^2)^{1/k}.
$$
Use ZR2a with $r=40h$, $r'=h$ and depth $\lfloor j/2\rfloor$. Since $\delta\asymp\beta^2$, we obtain $\mathcal B_h\lesssim s$. If $h>1/320$, this already follows from the $\Delta(L)$ bound, $s\ge c_* f_n(L)$ and the fixed-reserve simplification in ZR2. As $f_n(K)\le f_n(L)$ this completes the converse.

**Construction.** Denote the right side of ZR1 by $S_*$. If $S_*\ge c'\beta^2$ for a sufficiently small fixed $c'>0$, the no-panel code of SC7 with gain requirement $U$ works, because $a_K^2\le z^2+(a_K^2-z^2)_+\lesssim S_*$. Its primary code meets $q$, not just $q+h$, and its rate above the primary intercept is $O(\vartheta+f_n(K)+a_K^2)$, including the exact-storage case there.

Otherwise $K,H\ge d$ and $\mathcal B_h$ is small, since $\delta\ge\beta^2/2$. Take its minimizing $j$, with $\min(n,j)$ large, and begin with $L-j$ pilots. Release the lowest $1-h$ fraction of posterior variances, splitting ties by independent coins. On those paths run the ordinary GX3a bank code of cap $j$. On the remaining $h$ paths use all $L$ pilots and guess the bank bit fairly without probes. At $h=0$ release always. The bank archive, independent of the pilots, still attains both original endpoints and costs $r_{\rm pair}+O(\vartheta+f_n(j))$. Deployment error is at most $(1-h)q+h/2\le q+h$. The posterior frame estimate is equivariant and its expected variance satisfies
$$
 \bar\Delta\le \mathcal T_h(L-j)+\Delta(L).
$$
The early contribution is exactly the first term and the late contribution is bounded by the full potential-stream expectation. The release rule uses only observable pilot data.

All paths still have room for $d$ panel signs. The pilot schedule is independent of the calibration service, so the active part of FI4 ($k=1$) or QC3's construction ($k=2$) now uses this $\bar\Delta$. Indeed $S_*<c'\beta^2$ ensures $\lambda\ge\beta$ and sufficiently small $\bar\Delta$; at the tangent contact $\eta/\beta^2+(z-\lambda)_+/\beta=O((c')^{1/4})$. The rounded stop mixture and unencoded read positions there cost at most
$$
 R_{\rm ref}+O(C_k+\delta\bar\Delta^k+\ln(en)/n).
$$
The sign posterior uses the actual record, the FW2 test is sound with its matched pricing, and the frozen vote factor cancels in the edit loss even when the bank answer is a fair guess. This is one feasible interleaved code; $\ln(en)/n\le f_n(j)$ absorbs rounding. Together these bounds prove ZR1. $\square$

### ZR5. Where the order separation begins

Take the clean $C_2$ examples FI5 ($k=1$) or QC4 ($k=2$), with $\xi=0$ so $h=\tau$ and $q=b$. In particular $\lambda=1$, $\eta=0$ at the tangent contact, $H\ge d\ge2$ with $d$ fixed, $n=L=K-d\to\infty$, $\Gamma=(\ln L)/(kL)$, and the contact uses $\beta=3/5$. Uniformly over $0\le h\le\delta_*-1/100$ one has
$$
 \boxed{\quad
 r^*_{\rm int}-r_{\rm pair}(a,b)-R_{\rm ref}
 \ \asymp\ \frac{(\ln L)^2}
 {L\left[\ln\ln L+\big(k^{-1}\ln L-\ln(1/h)\big)_+\right]} .
 \quad}\tag{ZR5}
$$
Use $\ln(1/0)=+\infty$. Thus with $h=L^{-\alpha}$, fixed $\alpha>0$, the free $O(\ln L/L)$ regime holds for $\alpha<1/k$, whereas at and above $1/k$ the order is the ordered one. At intermediate moving exponents the gain over ordering can itself have intermediate orders. This is a scheduling effect in **excess rates**, not a change in the optimal unrestricted archive constant.

**Proof.** Put $\ell=\ln L$, $A^2=\ell/k$, $B=\ln\ell+(A^2-\ln(1/h))_+$. Then $B\in[\ln\ell,\ln\ell+A^2]$. The weak-frame term is zero eventually since $A_K\to1$ and $u<z^2$. By ZR1 and ZR2 use the surrogate $\mathcal D_h(P)$ in the minimum. For this binary group, with $a^2=A^2(1-j/L)$, the surrogate is comparable to $Q(Y(a,z_h))$ also for $a<1$, since both quantities are bounded above and below by positive constants there. Likewise $\Delta(L)\asymp Q(A)$. Its $k$-th power is at most a constant times $L^{-1}$.

For the upper bound set $j=\lfloor LB/(10A^2)\rfloor$, so $f_n(j)\lesssim\ell^2/(LB)$ and $a^2\ge A^2-B/10$. Write $y=Y(a,z_h)$. For $h>0$, $z_h^2\le\ln(1/h)$ by shifting the tail. For all $h$,
$$
 y^2\ge a^2,\qquad y^2\ge2a^2-z_h^2
$$
by expanding when $a>z_h$. These give $y^2\ge A^2-(\ln\ell)/5$: if $\ln(1/h)\ge A^2$ use the first, otherwise use the second. Thus $Q(y)^k\lesssim L^{-1}\ell^{k/5}\lesssim\ell/L$, as required.

For the lower bound, if $B\ge A^2/16$ use $f_n(L)$. Otherwise at every $j\le 4 LB/A^2$ the bank term alone suffices, by monotonicity and $\ln(4 LB/A^2)\sim\ln L$ uniformly there. For larger $j$, $a^2\le A^2-4B$. If $z_h\le A$, the Gaussian lower tail gives
$$
 z_h^2\ge\ln(1/h)-\ln(1+A)-O(1)
 \ge A^2-2B
$$
eventually. In all cases $z_h\ge a$, so $y=a$. Thus
$$
 Q(y)^k\gtrsim\frac{\exp(4kB)}{L(1+A)^k}
 \gtrsim\frac{\ell^2}{LB}.
$$
The common fixed $\delta>0$ does not truncate this vanishing lower order. This proves the claim. $\square$

**Finite check on the tail operation.** Take $C_2$, $P=16$, $\Gamma=1$, and $a=\sqrt{P\Gamma}=4$. For $b'=1,2$ put $r_{b'}=Q(a-b')-Q(a+b')$. Then
$$
 .00001104<r_1<.00001105,\qquad
 .002338<r_2<.002339,\qquad
 71000<\mathcal T_{r_1}(P)/\mathcal T_{r_2}(P)<72000 .
$$
These are selected prefix variances, not ratios of total rates. The real part of the normalized sum has symmetric mixture density $e^{-v^2-a^2}\cosh(2av)/\sqrt\pi$, with posterior variance $\operatorname{sech}^2(2av)$. Thus the optimum keeps $|v|\ge b'$, and
$$
 \frac{4Q(a+b')}{1+2^{-4ab'}}
 \le\mathcal T_{r_{b'}}(P)
 =4\int_{b'}^\infty\frac{e^{-(v+a)^2}}{\sqrt\pi(1+e^{-4av})}\,dv
 \le 4Q(a+b').
$$
The intervals follow by the finite calculation in `repro/check_reserve.py`: use $\pi/4=\arctan(1/2)+\arctan(1/3)$ with 112 terms and the first omitted term for each alternating series, take reciprocal square roots by bounding integer squares on a $10^{-54}$ grid, then integrate the first 228 terms of the exponential series on $[0,j]$, $j=2,3,5,6$. The first omitted integrated term bounds the error because the alternating magnitudes decrease in the tail.
