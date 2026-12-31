# Pass 4 — optimal faces, a zero-cushion edge case, and the first binding edit

**Disposition: accepted in the stated scopes.** I audited the listed drafts, not the binding or typographical details of a later generated monograph. I checked the cuts from GE1, FW1–7, SC1–7 and FI1–5 used here and did not re-prove the full archive obstruction. I found no counterexample to GE5–7a, ED0a or QC1–4 with their actual hypotheses. Section 2 gives quantitative constants for the mixed equivalent. Sections 3–5 are **additional mathematical results**, not premises needed to repair those chapters: the entire one-sided radius diagram; the sharp deterministic half-log finite penalty (not just a kernel); and a maximal scheduling separation uniform in the relative blocklength and gauge resolution.

| Reviewed draft | SHA-256 |
|---|---|
| `M2e_faces.md` including GE7a | `0D4E438F45F6E8F0C0970167421A2B75BAB174AA8536587610FEDA151151B126` |
| `M2a_edits.md` including ED0a | `D2261F6E6EE5469336D5ECF0C45AB7C9BF3119370279C57CFB4E7C36A4454C9A` |
| `M3e_tangent.md` including QC4 | `5FA39216A29C4CFD700379C1E74936275CB9E3F5786C8AA290CC71BD576C719B` |
| `M3e_tangent.md` with fixed-contact coefficient paragraph | `AD8443BD2699AD2D68C33FC3DA43D1E5106D12A14AA579CEAB75D10578D3F342` |

## 1. Adversarial checks and boundaries

**GE5.** The old feasible moment set is compact after taking the convex hull in finite dimensions. All independent posterior-mean equations must be included (i.e., an independent set spanning the required means). The maximum number of atoms claimed is valid for the full moment vector and not a claim that each finite block implements those weights. The epigraph separation normal has a nonzero rate component at a feasible benefit because the point at the same benefit and optimal rate is in the free disposal set. The directional quotient is squeezed between the maximum old-optimal benefit and the benefits at the supporting maximizers; their cost gaps vanish. Non-monotone menus do not yield radius intervals. Requiring a common update across all labels after convexification could invalidate the price. The manuscript excludes this operation.

**GE6.** Testing the lower bound against *mixtures*, not just moving optimal atoms, is necessary. The positive old prices bound each active inequality slack by a constant times $s$. Strict positivity of the Hessian gives second moments $O(s)$ near the atoms; compactness and the finite zero set give outside mass $O(s)$ for each fixed neighborhood. Consequently the weight perturbations, found from the independent columns, are $O(\sqrt{s})$. Dividing the moment equations by $t$ and using the **unnormalized** first moments divided by the old weights is legitimate since each new weight converges to a positive number. The displacement variance discarded by Jensen cannot improve the lower coefficient. Shrinking the neighborhoods changes the rescaled first moments only by $O(s/t)$ at fixed radii. This addresses high-benefit outliers of mass comparable to the square of the displacement. In the other direction the local right-inverse iteration corrects all equalities and positively priced inequalities exactly. Nothing here asserts uniformity if the contacts or the old prices also move. The zero-tangent proof uses the extra quadratic Taylor bound, not just continuous differentiability.

A useful negative control for GE6a: let the only old constraint on the signed posterior be zero mean. Take $C=\Phi(m)$, $b(m)=|m|^{3/2}$, compact menu $[-1,1]$. There is just the contact at zero, with $\ell''(0)=1$ and zero benefit derivative. But $b$ lacks the claimed quadratic remainder. Then attaining benefit at least $t$ has rate exactly $\Phi(t^{2/3})\sim t^{4/3}/2$: Jensen gives $E m^2\ge t^{4/3}$ and convexity of $\Phi(\sqrt{\cdot})$ gives the lower bound, attained by the two symmetric points. So the stronger remainder assumption has content.

**GE7 and GE7a.** The tangent has displacements $(u,-u)$ in the magnitudes and weight perturbations $(-u/(2r),u/(2r))$. The mass term in its benefit derivative must not be omitted: at $\lambda=r$ the derivative is $ru/2$, not $ru$. The coefficient is therefore exactly $1/[2r^2(1-r^2)]$ for a radius deficit raised to the fourth power. The near-contact multiplier and equal intercept calculation passes; the signed means are not probabilities. Section 3 shows what happens after the multiplier on old reliability hits zero. Achievability using GE4 in the manuscript is a fixed-parameter limit. It does not give a uniform finite-length approximation as the radius moves. Section 4 supplies one for this experiment.

**ED0a.** The old exact delayed bit is recovered from the label alone, so conditioning on a public tape still requires at least $2^n$ labels for a.s. tapes. Giving the encoder the independent second word does not reduce this requirement. At each reached strict panel prefix its prior stays fair. With $l\le d$ signs remaining, calibrated risk net from completion is $\beta/2-l(\beta-t)/(2d)\ge t/2$; matched information net is $\Phi(\beta[\beta-l(\beta-t)/d])>0$. At the full record the optimal prediction is the product sign. Independent frame, sign and pilot noise give conditional target mean $yc\beta X_i S_i Q_g$, not a rule depending on the hidden truth. The unitary action commutes with the pilot posterior and the real coefficient. The radius and no-other-site checks are exact. For a normalized Gaussian pilot at energy $s>0$, $E|Q_g|^2\ge s/(1+s)$ by covariance and Cauchy–Schwarz. This shows strict response utility without a perfect frame. The *extra* split label should use an independent invariant bit, not the phase itself; this is precisely the stated ED0 construction.

**QC1–4.** I tested the possibility of accidentally treating the angle frame as independent of the selected sign or of a completion event. It is independent of the all-bank pre-panel bias for the free lower cut, not necessarily of the terminal bias or the event. After conditioning on the whole banks in FI2, the final informative product is independent of the decision to complete conditional on the bank background and the pilot and strict-prefix tapes. This suffices for the selected-frame cut. One may give all pilots on the completion subset up to $L$ because requesting pilot $L+1$ already precludes completion. Conversely the ordered proof must choose the residual pilot cap *before* inspecting those observations. QC3 uses each argument in the right class. The construction uses acquisition-order independence of the intended calibration positions and pilot screen, not an assertion about arbitrary optimal choices.

Writing $v$ for stop mass, $s$ for rate above the old intercept, the lower proof gives explicitly
$$
 |v-w|\le\frac{30}{13}\left(\frac{s}{\beta^2}+\frac{\sqrt{32s}}{\beta}\right).
$$
The choice $s<10^{-11}\beta^2$ suffices for $w/2<v<2w$, the strict $3\gamma/4$ deployment loss bound, $\Pr(m>t)<.01$, and $\Pr(A_c^c,m\le t)\le171s/\beta^2$. The constant 72 for the old contact need not work for the new contact. The reversal from $g_+\lesssim \beta\sqrt{s}+s$ to $s\gtrsim\beta^2\Delta^2$ does require the small-$s$ case split, as done in QC3. In the ordered and free cases the extra $a_K^2$ term must be evaluated with $U=u+\eta$, not the old $u$. The lower bound for this term remains valid since $z^2-\beta^2>21\beta^2/100$ and $R_0\le w(25/18)(16/9)\beta^2$. When the right side is not small relative to $\beta^2$, the no-panel cost is absorbed even as $\beta$ tends to zero. Otherwise $m-z=o(\beta)$ and $v\ge w/2$ hold uniformly for the contact used by the code. Rounding stops **up** does not hurt either inequality. In the free construction the reserve enables a rare missed bank read. It is not permissible to extrapolate this construction to $D_{\rm dec}=q$.

Finally $\Gamma=(\ln L)/(2L)$ in QC4 gives the frame charge $\Delta(L-j)^2\asymp e^{j\ln L/L}/(L\ln L)$ for $j=o(L)$ in its specified range. At the fourfold cutoff this is at least of order $(\ln L)^3/L$. This direction uses the lower frame estimate and monotonicity, not an upper estimate on tracking error. The separation is in excess rates, not total storage.

## 2. Quantitative form of the QC2 neighborhood

I also independently confirmed the added finite coefficient paragraph. In order $z,C_\lambda,C_g$, the floors after multiplication by $10^{26}$ are
```text
71655870307396252141048044
111585603828740777048634
15176603259399921995035922591
```
Both ends of each rational interval lie strictly inside its one-unit bracket at this scaling.

In QC2 set
$$
 d=\frac{\eta+u\Delta}{w}+(z-\lambda)_+^2,\qquad
 e=\sqrt d/\beta .
$$
This $d$ is a deficit, not the number of signs. If $0<e\le1/64$, the root and dual certificate of QC2 work, and
$$
 1-e/4\ \le\
 \frac{R_{\rm add}}{w\Phi''(z)d^2/(2D_*^2)}
 \ \le\ 1+9e .
$$
These constants are absolute over both parameter regimes, even for any independent posterior amplitude in $[0,1]$ in the fixed-schedule argument.

**Proof.** Use $z-t\ge13\beta/30$ and $7\beta/5<D_*\le2\beta$, the latter from $(z-t)+(\beta^2-t^2)/(z-t)$ using the geometric mean below and $\beta-t\le z-t\le\beta+t$ above. We have $\lambda>\beta$ and $\Delta\le w e^2$. The actual deficit $d_0$ in QC2 lies between $(1-e/384)d$ and $d$ since $2z(z-\lambda)_+\Delta\le(8w/3)ed$. Also $0\le A'-A\le3e^2\beta$, $2z-3e\beta\le H'(z)\le2z$. Thus $H'(z)-A'\ge4\beta/3$ and the slope thereafter is nondecreasing. The root displacement $\xi=m-z$ satisfies $0<\xi\le3d/(4\beta)$ so $m<.801$. The mean slope between $z,m$ lies in $[D_*-4e\beta,D_*+2e^2\beta]$. Therefore
$$
 1-e/16\le \xi D_*/d\le 1+4e .
$$
Indeed $(1-e/384)/(1+2e^2)\ge1-e/16$ and $(1-3e)^{-1}\le 1+4e$. In the pricing formula the numerator is at most $3(m-t)\xi$ and its denominator at least $(m-t)4\beta/3$. Hence $\chi\le2e^2$ and $\alpha\ge m(1-2\chi)>\beta$. These signs suffice, and even rule out extra high-bias reads outside the sound menu by $\alpha(\beta-t)>\chi\beta^2$. Now $1-2e^2\le v/w\le1$ and $\Phi''(m)/\Phi''(z)\le1+3e^2$ by $m<.801$ and the bound on $\xi$. Applying the integral Taylor bounds to the final QC2 identity gives the result by $(1-2e^2)(1-e/16)^2\ge1-e/4$ and $(1+3e^2)(1+4e)^2\le1+9e$. $\square$


## 3. Exact phase diagram for the entire GE7a problem

This extension keeps the GE7 one-sided interval and the fixed request $B=r^2/2$. Put
$$
 \lambda_0=1-\sqrt{1-r^2},\qquad
 \lambda_1=1-\sqrt{1-r},\qquad
 L(p,q)=\frac{2[J(p)-J(q)]}{\Phi'(p)+\Phi'(q)},
 \quad J(t)=-\tfrac12\ln(1-t^2).
$$
Here $0<\lambda_0<\lambda_1<r$, and $J$ is the same function as in GE7a. For $\lambda_1<\lambda<r$ use
$$
 p_0=\lambda^2/(2\lambda-r),\qquad q_0=r p_0/(2p_0-r).
$$
There is a unique $\lambda_c\in(\lambda_1,r)$ solving $L(p_0,q_0)=\lambda_c$ at that radius. The optimal **total** label rate $R$ (subtract $\Phi(r)$ to get the increment) is as follows:

* $\lambda<\lambda_0$: infeasible. At equality $R=\ln2$. For $\lambda\ge r$, $R=\Phi(r)$.
* For $\lambda_c\le\lambda<r$, put $(p,q)=(p_0,q_0)$.
* For $\lambda_0<\lambda<\lambda_c$, take the unique root with
$$
 \frac{r^2+\lambda^2}{2\lambda}<p<1,\qquad
 q=\frac{B p}{2\lambda p-\lambda^2-B},\qquad L(p,q)=\lambda .
$$
In the last two cases $R=[q\Phi(p)+p\Phi(q)]/(p+q)$. The optimal signed-mean law is supported on $p,-q$. The old reliability inequality has slack precisely in the low-radius interior branch and at the feasible endpoint $\lambda=\lambda_0$ for this optimum.

**Proof.** For every posterior mean $m$, $h_\lambda(m_+)\le h_\lambda(1)m_+$ and $E m_+\le1/2$. Thus feasibility is equivalent to $h_\lambda(1)\ge r^2$ by perfect revelation, and equality forces $|m|=1$ a.s. For $\lambda\ge r$ use the old optimum.

For $0<q<p<1$ write $P=\Phi'(p), Q=\Phi'(q)$. Then
$$
 L(p,q)=\frac{2\int_Q^P \tanh v\,dv}{P+Q}.
$$
It increases strictly in $p$ and decreases strictly in $q$ since the upper-end value times $P+Q$ exceeds the integral and the lower-end value is positive. With $q$ fixed in $(0,1)$ the limit as $p\uparrow1$ is 2. As $\lambda$ rises from $\lambda_1$ to $r$, $p_0$ decreases from 1 to $r$, $q_0$ increases from $r/(2-r)$ to $r$ and $L(p_0,q_0)$ goes from 2 to zero. This proves existence and uniqueness of the transition.

For $\lambda_0<\lambda<r$ put $p_d=(r^2+\lambda^2)/(2\lambda)$, so $r<p_d<1$ and $h_\lambda(p_d)=r^2$. On $p_d\le p\le1$ the stated formula $q=q_\lambda(p)$ decreases strictly from $p_d$ to a positive number below one. Thus $L(p,q_\lambda(p))$ varies from zero to 2. The solution at $\lambda<\lambda_c$ has $p>q$ and $p>\lambda$. Give mass $q/(p+q)$ to $p$, the rest to $-q$. Its edit benefit is exactly $B$. Its reliability $2Bp/h_\lambda(p)$ is strictly greater than $r$: for $\lambda\le\lambda_1$, $h_\lambda(p)/p<h_\lambda(1)\le r$. For $\lambda_1<\lambda<\lambda_c$ note $h_\lambda(p_0)=rp_0>r^2$ and $q_\lambda(p_0)=q_0$. Since $L(p_0,q_0)>\lambda$, the root is below $p_0$ and again $h_\lambda(p)/p<r$. At $\lambda\ge\lambda_c$ in the remaining branch, the GE7a split meets both targets with equality.

For optimality use the same multipliers as GE7a. In both branches $\chi>0$ and
$$
 \alpha=\tfrac12[\Phi'(p)+\Phi'(q)](1-L(p,q)/\lambda)\ge0.
$$
The price $\alpha$ vanishes whenever the old constraint is slack. The negative half has a strictly convex objective with minimum at $-q$. The positive half has derivative zero at $p$ and equal value $-J(q)<0$ there. Even if $\chi>1/2$, this remains the unique minimum: on $[0,\lambda]$ the second derivative $\Phi''-2\chi$ is increasing, and above $\lambda$ the derivative of the objective is strictly increasing with zero at $p>\lambda$. Thus it decreases then increases in derivative (possibly just increases); the only competing minimum is at 0, worth zero. This checks global support without incorrectly extending strict convexity to very small radii. Integration proves the formula. The limiting coding statement follows from GE4 at the two full-support posteriors and from exact storage at the endpoint. $\square$

## 4. A sharp finite correction for GE7a, with no private coins

Let $r\in(0,1)$ be fixed and $\lambda$ range over **any compact subset of $(\lambda_0,1]$**. Let $N_n^*$ be the minimum label count for the GE7 one-sided problem at $B=r^2/2$ on iid fair signs, blocklength $n$, uniform independent query, pointwise edit bound and mean performance constraints. There is no auxiliary observation. The following law holds uniformly, even as $\lambda$ crosses $\lambda_c$ or $r$:
$$
 \boxed{\qquad \ln N_n^*=nR+\tfrac12\ln n+O(1).\qquad}
$$
Here $R$ is the total rate of §3. The lower bound admits stochastic encoders and public tapes; the upper bound uses just deterministic encoding. It is not valid at $\lambda_0$, where the exact count is $2^n$. Near $r$ this yields a joint finite-length and moving-radius expansion using GE7a or GE7, not just an iterated coding limit.

**Uniformity.** Use $p=q=r,\chi=\nu=0,\alpha=\Phi'(r)$ at $\lambda\ge r$. Elsewhere take §3's solution. The roots vary continuously by strict monotonicity and the defining equations: on the inactive branch the denominator of $q_\lambda$ is at least $B$, the diagonal and the $p=1$ limit exclude endpoint escape in the open interval, and the two branches agree at $\lambda_c$. Thus $p,q$ are bounded away from 0 and 1, the weights are bounded away from zero, all prices are bounded, and $J(q)$ is bounded below by a positive constant.

**Converse.** Fix the public tape. Given a label, denote the command at position $i$ by vote $a_i=\pm1$ and edit $b_i\in[0,\lambda]$. One may optimize both conditionally and deterministically, because these two reports do not compete for another resource. For the sign word $X$ set
$$
 S=\sum_i[t_i X_i-\chi b_i^2],\qquad
 t_i=\alpha a_i+2\chi b_i-\nu,\qquad \mu=\alpha r+\chi B.
$$
The unconditional expected score of the executed commands, averaged over the tape, is at least $n\mu$ by the reliability and edit specifications and the fair prior. From the two supporting contacts,
$$
 \mu-J(q)=R,\qquad \ln\cosh t_i-\chi b_i^2\le J(q).
$$
Indeed $\ln\cosh t=\max_{|m|\le1}(tm-\Phi(m))$ by differentiation, and $a_i m\le|m|,\ 2b_i m-b_i^2\le h_\lambda(m_+)$. The contact equality for $R$ follows by complementarity, including the branch with slack.

Under the uniform word law tilt by $e^S/E e^S$ for this **fixed command vector**. There are constants $c,C>0$ such that for every real $x$,
$$
            \Pr(S\ge x)\le C n^{-1/2} e^{nJ(q)-x}.
$$
To see this, choose $c$ so small that $c^2/2\le J(q)/2$ uniformly. If fewer than $n/2$ coefficients have $|t_i|\ge c$, the log-moment bound gains at least $nJ(q)/4$ by $\ln\cosh t\le t^2/2$, which suffices. Otherwise under the tilt these independent signs still have both probabilities bounded below by some $\epsilon>0$ because the coefficients are bounded. Flip their orientations if needed. Each such sign is a mixture of an independent fair sign with probability $2\epsilon$ and a residual sign otherwise. Except on probability $O(1/n)$ by the variance bound, there are at least $\epsilon n/2$ active fair signs. Condition on their indices and all other signs. In any half-open interval of length $c$, their possible plus sets form an antichain since adding a plus increases the score by at least $2c$. With $l$ active signs this has probability at most $\binom l{\lfloor l/2\rfloor}/2^l=O(1/\sqrt l)$: a uniform random ordering's chain meets at most one such set and hits each prescribed size-$j$ set with probability $1/\binom lj$. The central mass for $l=2m$ is $\prod_{j=1}^m(1-1/(2j))\le1/\sqrt{m+1}$, and the odd case is no larger. Undo the tilt on the successive intervals $[x+kc,x+(k+1)c)$, $k\ge0$, and sum the geometric weights. This proves the tail bound.

No encoder can score above the maximum over its $N$ label vectors. Union bound on that maximum, integrate its excess over $n\mu-1$ and average over the tape. This gives
$$
 n\mu\le n\mu-1+C e\,N n^{-1/2}e^{-nR},
$$
as required. No independence between the scores of different labels is used.

**Upper bound: two strips of opposite error.** The old and new constraints need not have the same units, and controlling only their priced sum is insufficient here. Use the two contact commands: predict the sign of the contact, and on its positive branch edit by $\min(p,\lambda)$, otherwise by zero. With $v=q/(p+q)$ the forward probabilities of the positive command at source $+1,-1$ are
$$
     a=v(1+p),\qquad b=v(1-p).
$$
Both and their complements are bounded away from zero. Let $D_+,D_-$ denote the KL of these two Bernoulli rows from $\operatorname{Bern}(v)$. Then $R=(D_++D_-)/2$. For a fixed input word with $j$ positive signs and a command sequence, let $e,d$ count the positive commands on the positive and negative source positions respectively. Under the forward product law they are independent binomials. The log density from the iid command law of marginal $v$ is
$$
 \imath=jD_++(n-j)D_-+c_+(e-ja)+c_-(d-(n-j)b),\quad
 c_+=\ln\frac{1+p}{1-q}>0,\qquad c_-=\ln\frac{1-p}{1+q}<0.
$$
These coefficients are uniformly bounded and $c_+$ is bounded below. Set
$$
 T=j-n/2,\quad d_0=(n-j)b,\quad e_0=ja-T(D_+-D_-)/c_+.
$$
Then $\imath=nR+c_+(e-e_0)+c_-(d-d_0)$ and the unconditional means of $e_0,d_0$ are $na/2,nb/2$.

Draw $\lceil \sqrt n\,e^{nR}\rceil$ iid command vectors with independent entries of positive probability $v$, the same list for the whole cube. For $|T|\le n^{2/3}$, $0\le g\le \lfloor n^{1/3}\rfloor$ integer and a fixed large constant $A$, set $l=A(1+T^2/n)+g$. Use two strips, one on each side of $d_0$, each containing all integers with $\sqrt n/8\le |d-d_0|\le\sqrt n/4$ on that side, setting
$$
 e=\left\lfloor e_0+\frac{-l-c_-(d-d_0)}{c_+}\right\rfloor .
$$
These counts are admissible for large $n$. Every pair has $nR-l-c_+<\imath\le nR-l$. Under the forward law the mass of **each** strip is at least
$$
 c n^{-1/2}\exp[-C(1+T^2/n+l^2/n)]
$$
for constants independent of $A$ (the threshold length may depend on $A$). In fact a binomial of length $m$ at count $i$ is a mode at parameter $i/m$ and has mass at least $1/(4\sqrt m)$ there by the variance bound in a radius-$\sqrt m$ interval. Changing to parameter $a$ multiplies mass by $e^{-mD(i/m\Vert a)}$, at least $\exp[-(i-ma)^2/(ma(1-a))]$ by $\ln x\le x-1$, and similarly for $b$. Here both lengths are at least $n/3$, deviations are $O(|T|+\sqrt n+l)$ and there are order $\sqrt n$ distinct pairs per strip. This proves the stated bound.

Undoing the density ratio now gives expected list occupancy per strip at least $c\exp[l-C(1+T^2/n+l^2/n)]$. First choose $A>2C$ and then take $n$ large, so $l^2/n=O_A(n^{-1/3})$ uniformly. Both strips are occupied except with probability at most $2\exp(-c' e^g)$ by independence over list entries. Use the first $g$ with both occupied; choose any one available vector from each strip. The successful $g$, set to zero on failure, has expectation $O(1)$ uniformly by summing the bounds for failure at each individual $g$; independence between strips or different $g$ is not needed. Failure for all $g$ has probability at most the bound at the last one. Also $\Pr(|T|>n^{2/3})\le2e^{-2n^{1/3}}$ by $E e^{sT}=\cosh(s/2)^n\le e^{ns^2/8}$ and optimization. Since $E T^2=n/4$, averaging over list and input gives a fixed list for which the mean of $1+l$ on success plus $n$ times the combined exceptional probability is $O(1)$. Use an arbitrary index on exceptions.

On all successful words choose between the two stored candidates **deterministically** in any fixed order over the input cube. If the cumulative deviation $d-d_0$ is positive choose the lower strip, otherwise the upper one. Absolute cumulative deviation stays at most $\sqrt n/4$. The word law is uniform, so the mean deviation on successes (without renormalization) is $O(\sqrt n\,2^{-n})$. Since $|c_+(e-e_0)+c_-(d-d_0)|\le l+c_+$ and exceptions contribute $O(1)$ to either mean, both $E d-nb/2$ and $E e-na/2$ are $O(1)$. Each total expected service score is linear in $n,j,e,d$ at the two commands, so both targets are missed by at most a fixed constant in **total**, not per-coordinate, units. Exact storage on a fixed number of reserved coordinates suffices: apply the list argument to the rest. It improves reliability by $1-r>0$ and benefit by $h_\lambda(1)/2-B>0$ per reserved coordinate uniformly on the specified compact set. The log label cost is $nR+\tfrac12\ln n+O(1)$. If desired use the true posterior for the final vote and edit separately; neither modification worsens its own constraint. There is no demand here that each label realize the ideal posterior exactly. This proves the sharp finite correction. $\square$

**A finite cushion relative to the old finite optimum.** The same proof with $p=q=r$, $\alpha=\Phi'(r)$, $\chi=\nu=0$ and no edit gives $\ln N_n^{\rm old}=n\Phi(r)+\tfrac12\ln n+O(1)$. Thus
$$
 \ln N_n^*-\ln N_n^{\rm old}=n[R-\Phi(r)]+O(1).
$$
In particular along $\lambda\uparrow r$ the additional total log-cardinality is asymptotic to $n(r-\lambda)^4/[2r^2(1-r^2)]$ if $n^{1/4}(r-\lambda)\to\infty$. If $n^{1/4}(r-\lambda)$ remains bounded, only a bounded additive overhead is needed; this does not prove it is exactly zero.

**Interface with the primary bank theorem.** In GE2's independent joint setting, append these deterministic labels to FW5. For $(p_{\rm bank},q_{\rm bank})$ in the noncritical neighborhood the joint optimum is $r_{\rm pair}+R+\Theta_\gamma(f_n(k))$ under the corresponding fixed bank cap, with constants also depending on $r$ and the specified compact set. The lower order uses GE1 and AR1K, not the half-logarithm just proved for the isolated sign word. Giving the editor an additional observation of the sign not simulable from the full bank and label, or controlling one global norm across hidden coordinates instead of the pointwise response interval, would be a different problem.


## 5. Uniform maximal scheduling gap, including resolution and blocklength

This gives an order upper bound on **all** gaps of the FI5 and QC4 kind, as well as an attaining choice of pilot energy. Compare the same endpoints and use the fixed deployment reserve of FI1 for both schedules. Assume $K,H\ge d$, $L=K-d\ge1$, $N=\min(n,L)$, $k=1$ at the positive-price contacts (SC7a and FI1) or $k=2$ at the tangent contacts (QC3). Use $\kappa=\sin(\pi/M)$ for $C_M$, and $\kappa=0$ for $U(1)$. Define
$$
 Q=\frac{\delta\kappa^{2k}}{f_n(L)},\qquad
 T=\frac{N}{L}\ln(e+Q),\qquad
 \mathcal A=\frac{1+T}{\ln(e+T)}.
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

## 6. Independent reproducibility and limits

Run `python -B -X utf8 repro/check_review_cushion.py`. No third-party module, external data, manuscript extraction or author's interval library is used. The interval logarithm shifts to $[1,2]$, then uses $2\operatorname{atanh}(z)$ at $0\le z\le1/3$ on an integer grid. Recurring floor errors in powers of $z$ are less than $9/8$ grid units since each new error is contracted by $z^2$ before the next floor. Bounding the contribution including division by four units per retained term plus a geometric tail gives outward enclosures.

The verification exercises 1,568 sign trajectories with an independent nuisance split, exact positive panel net and response identities, a finite old-optimal face with differing benefits, both sides of the multiplier transition in the one-sided problem, 48 mixed QC2 root and price enclosures down to $\beta=10^{-7}$, 258 full-menu support tests, scalar bounds for the entire explicit neighborhood, antichain counts, 4,032 two-strip candidate count pairs, and 24 power-of-two scheduling regimes with interval bounds. It additionally tests the first-order mutual-information compensation obtained by perturbing forward rows $W$ toward the marginal $v$ by a signed multiple of type bias: the derivative in that direction is $-\sum_t\pi_t[D(W_t\Vert v)+D(v\Vert W_t)]$, strictly negative off independence. This latter check is not needed for the sharper strip construction.

Nontrivial rational pilot reliability laws test the algebra of clipping and the exact posterior menu; they are not claimed to coincide with Gaussian posteriors. The scheduling checks evaluate the **high-energy proxy of GX2a**, not a computed exact Gaussian MMSE. The analytic comparisons, not finite enumeration, establish all limiting claims. The extensions in §§3–5 should remain distinguished from independently rechecked author statements unless adopted and separately audited.
