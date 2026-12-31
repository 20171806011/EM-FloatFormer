## Finite-length refinement. Why an inner distribution and an archive differ

The four-KL converse can also be made sharp at **full** depth without requiring a code. It has half the logarithmic charge of a uniform-fiber construction. This distinction matters when a joint label mixes primary and secondary information. Here we use AR's notation; $a,b$ are allowed to vary in a displayed rectangle **only** inside the finite marker and counting arguments.

### RA0. Conditioning, tiling and a finite thinning refinement

Refine $W$ by a pre-request report $C$, keeping the same two center maps and residuals. Subtract the four costs before and after refinement. Cross-entropies cancel, and the other terms pair by the two entropy chain rules. Thus exactly
$$
 \mathscr L(W,C)-\mathscr L(W)=2I(U,V;C\mid W).
 \tag{RA0}
$$
This prices common information, not a free report chosen *after* seeing the query.

In the original fixed-budget problem $b+L_k(\varepsilon)$ is in fact a limit and the infimum over individual lengths for each fixed $\varepsilon>0,k$. Write $f_m$ for the feasible infimum at length $m$. AR4b gives a feasible code at **every** sufficiently large length $b'\ge b_0$. Repeat any feasible length-$m$ code using independent blocks and fill the remainder with a single block of length in $[b_0,b_0+m-1]$. Label counts multiply, the same side is erased in every block, and a query uses only its block. Both endpoint bounds survive averaging and the last block costs at most $(b_0+m)/n$ in mean error. Thus $\limsup f_n\le f_m$ by arbitrarily close approximations. The reverse inequality for the infimum and liminf is immediate. Repetition to common length and mixing by public tape also prove convexity in $\varepsilon>0$; there is no assertion of finite attainment.

**RA0a (summed thinning cost at most three times the initial KL).**

Use the same inspection and stopping history as in AR8a+, stopping **after** the inspections and **before** the last natural arrivals. Keep its time redraw for the inspected and unprocessed members. Conditional on the original set and stopped history, the unused times are independent uniforms on their surviving integer intervals: every constraint on a time not yet used is simply nonarrival up to the last round in which that site could have been seen. The inspections depend only on the preceding history. Hence neither redraw changes the history and the extra unprocessed-member cost is at most $n/(2N)$. The full-history posterior cap passes to the coarser report by averaging the indicators of membership in $E\setminus A$.

At an inspection the reference posterior $y\le d_0/4<x/4$ gives
$$
 D(x\Vert y)\ge x\ln(x/y)+y-x
 \ge x(\ln4-3/4)>.63x.
$$
The first inequality follows from $z\ln(z/u)\ge z-u$ on the complementary cell. For finitely many instances of total initial cost $0<J<\infty$, the expected number of inspected true members is at most $J/.63$ by the history chain rule. Take $N>2\max n$ and $NJ\ge10\sum n$.

Average over the common deterministic cutoffs $m'=N+1,\ldots,2N$ with weights
$$
 \omega_{m'}=\left[\tfrac12+(m'-N-\tfrac12)/N\right]/N.
$$
They sum to one. An inspection at $h$ contributes coefficient
$\mathbf1_{m'\ge h}\ln[(4N-h+1)/(m'-h+1)]$. For $h\le N+1$ it is pointwise bounded by the coefficient at $N+1$. For $h\ge N+1$ let $s=2N-h+1$ and $d=s/N$. Use the cells with right endpoints $i/N$, $i=m'-h+1=1,\ldots,s$. The weights are exactly the integrals of $3/2-d+t$ on these cells; the logarithm decreases. Thus the weighted average is at most
$$
 \int_0^d(3/2-d+t)\ln((2+d)/t)\,dt
 =\tfrac12d(3-d)\ln(1+2/d)+3d/2-3d^2/4.
$$
The tangent at 3 gives $\ln(1+2/d)\le\ln3+2(1-d)/(3d)$, with $\ln3<1.1$. The last expression is at most
$$
 1+109d/60-29d^2/30\le1+11881/13920.
$$
Consequently some **single** cutoff has total thinning cost at most
$[(1+11881/13920)/.63+.05]J<3J$. Its retention rate $m'/(4N)$ is in the required interval. For $J=0$ use independent thinning and for $J=\infty$ report all true members, as in AR8a+. The result is a constant improvement, not a claim of optimality.

### RA1. A sharper finite marker and the uniform-fiber bound

Work first with arbitrary joint laws, arbitrary deterministic centers, and the four costs at $(a,b)$. In fact the marker and the next section work **uniformly** for
$$
 p_0\in[.17240,.17241],\qquad q_0\in[.06237,.06239],
$$
using $a=p_0,\ b=q_0$ as local placeholders in the definitions of $c,M,\theta,w,A,B$. No entropy root identity is used until translating to archive slack. Write $\xi=\ln n$ and take $\xi\ge40$, $\mathscr L<2\xi$; in the converse statements outside these restrictions the bounds follow at once. Set $\sigma=k_U+k_V$. The marker calculations through AR9.2 do not need uniformity: AR6.3, the Hellinger comparison, and the entropy telescope use only the two conditional KLs. If $\sigma=0$ one may majorize it by $\max(1,\sigma)$ in the entropy estimates only, avoiding division by zero.

For clarity, the bounds used below are
$$
 \begin{split}
 \sum E H_s^2(Z_i,\eta_r(X_i))&\le6\sigma,\\
 \sum_{\rm int} E(r-1/2)^2&\le4\cdot10^6\xi^2,\qquad
 \sum_{\rm ext} E S\le3\cdot10^4\xi^2,\\
 \sum_{\rm int} E(x-X_i)^2+\sum_{\rm ext} E(x-q_r)^2&\le5\cdot10^6\xi^2.
 \end{split}
$$
Here $H_s^2$ means the squared Euclidean distance between binary square-root probability vectors, and all row symbols are from AR9a. The entropy estimates remain valid from $\xi=40$: for $0<v\le2\xi$, $v\ln(2en/v)\le2\xi^2$ by monotonicity. The interior entropy sum uses $400000\,\sigma\ln(2en/\sigma)$; the exterior exceptional $ES$ sum costs $(400/w+8/w^2)\sigma<10000\sigma$. The remaining $\sum V_*$ on the exterior is bounded by $10^6\xi^2$, and the off-exception $S$ charge adds at most $.001\sum V_*/w$. The gate $b/2-.0005c>.03$ ensures that a wrong three-state classification costs at least $.03^2$ in the last line above. Thus the expected number of misclassifications is at most $5\cdot10^6\xi^2/.03^2$. All these strict parameter gates are checked on the full rectangle. For the cell-frequency estimate the centered second moment of the center count uses $18/c^2<24$; retain the actual $K_X+\sigma<2\xi$ here.

The two marked-count tests can avoid a square-root loss.

* The expected number of **unmarked $01$ cells** is the expected sum of $Z_i$ over unmarked zeros because the marker depends only on $W,X$. On correctly classified such rows $r=S$ is exterior and $\eta_r(0)\le S$. Using $Z_i\le2\eta_r(0)+2H_s^2(Z_i,\eta_r(0))$ and charging all classification failures gives an expected count at most $6\cdot10^9\xi^2$.
* The expected number of **marked zeros with $Z_i<.056$** is at most $1.7\cdot10^{10}\xi^2$. Besides misclassifications, pay $4\cdot10^6\xi^2/.02^2$ for interior $r<.48$. Every other marked zero has $\eta_r(0)\ge\eta_{.48}(0)>.057$, so pay at most $6\sigma/.001^2$ for the remaining deviations. On good frequencies, excessive marking therefore forces more than $.003n$ deficient marks or
  $|\sum_{X_i=0}(Y_i-Z_i)|>.0002n$ since
$$
 .056[.18(1-a-.0002)-.003]-\theta b-.0001>.0002.
$$
  The latter sum is a martingale sum given $W,X$ of variance at most $n$.

On good frequencies the missing-mark threshold is greater than $.0003n$. With the original four-cell estimate and Markov and Chebyshev bounds,
$$
 \xi\Pr(\mathrm{bad})\le
 \xi e^{-\xi}\left[
  4\cdot10^{10}(1+2\xi)+
  \frac{6\cdot10^9\xi^2}{.0003}+
  \frac{1.7\cdot10^{10}\xi^2}{.003}+
  \frac1{.0002^2}\right]<7.
 \tag{RA1}
$$
The right side is below 7 already at 40 and decreases thereafter.

When the two conditional fibers are uniform, the AR9b proof is now unchanged except for $7$ instead of $1$ in the bad-point contribution. Each directional deficit $E(\xi-\ell-\lambda)$ is at most $1+10\ln10+1+7+2<40$. Thus $\mathscr L/2\ge\ln n-40$ on these fibers. AR4.1 implies $n\Lambda g_n\ge\ln n-40$ in the original model. The reduced cutoff in this paragraph is $40$, not a claim that the numerical constant is optimal.

### RA2. A matching arbitrary-law converse to AR1C

**Claim (RA2).** Under the AR1K conventions, for all $n\ge1$, all laws and deterministic centers, on the whole rectangle of RA1, irrespective of any reader,
$$
 \mathscr L\ \ge\ \ln n-40.
 \tag{RA2}
$$
In particular for parameters in a sufficiently small common neighborhood of $(a,b)$,
$$
 \inf_{W,U,V,I,J} \mathscr L = \ln n+O(1).
$$
The infimum here has **no uniform-fiber or coding constraint**. Near these biases the maximum conditional joint entropy subject to the two *average* one-count and center-error upper bounds $np_0,nq_0$ per word is
$$
 n[h(p_0)+h(q_0)]-\tfrac12\ln n+O(1).
 \tag{RA3}
$$
This applies even without exchangeability in the upper bound on entropy. AR1C supplies the construction. The lower bound in RA2 is half the leading cost forced by the two uniform conditional fibers. It is not the missing sharp adaptive small-depth constant.

**Proof.** Coarsen a general background to the two center maps as in AR1K. The four costs cannot increase, so it suffices to work with finite backgrounds. The reductions and marker in RA1 apply. Fix the direction $X=U,\ Y=I(W,V)$, suppress $W$ when convenient and use
$$
 \lambda(X)=\ln[P(X\mid W)/\pi_a^n(X)],\qquad
 \ell(X)=\ln[P(X\mid W,V)/Q_Y(X)].
$$
These are defined on the actual support. For each $W,V$, fixed distance $r$, and independent uniform permutations of the two position groups of $Y$, use exactly the AR9b chain $X^j$. A hit means a good point with positive conditional probability. Put
$$
 t_j=\max(0,\lambda(X^j)),\qquad u_j=t_j-\ell(X^j),\qquad
 R_j=\sum_{i>j:\ {\rm hit}}\min(1,e^{u_j-u_i}).
$$
On a true hit of class $j$ sample the chain conditional on that point, and put $R=R_j$; otherwise $R=0$. Under unconditional chain sampling the weight of a hit is now
$$
 e^{\ell(X^j)} Q_Y(\text{class }j\text{ at distance }r),
$$
not a constant likelihood on an entire distance layer. Indeed multiplying this by the reciprocal class size gives exactly its true conditional probability. This change lets the counting argument work on nonuniform laws.

For two hits $X,X'$ on a common chain, $Q_Y(X)=Q_Y(X')$ and **exactly**
$$
 P(X,V\mid W)e^{u(X)-u(X')}
   =P(X',V\mid W)e^{t(X)-t(X')}.
 \tag{RA4}
$$
This identity is the reason for the minus sign in $u$. After summing over the compatible opposite words and dividing by $P(X\mid W)$, the untruncated weighted mass is at most
$$
 \frac{P(X'\mid W)}{P(X\mid W)}e^{t(X)-t(X')}
 \le\max(1,e^{-\lambda(X)})e^{-2Ag}
$$
for a step of size $g$, exactly the marginal factor in AR9b. The marker is a function of $W,X$; the sampling denominator may still depend on $V$. More explicitly, a step adds $g$ ones from each of the $00,01$ cells. If both endpoints are good, $g\le2\delta n$, $\delta=.0001$. The chance of fewer than $.90g$ marked choices from the $01$ cells is at most $e^{-.007g}$ by the without-replacement bound in AR9b. Otherwise the subset of $2g$ zeros contains at least $.90g$ marks, so its fraction among all size-$2g$ sets is at most $e^{-4(.27)^2g}$. Taking the **uniform lower bound** on the two sampling denominators over compatible good points yields the factor
$$
 (2g+1)
 \left[
 \frac{a^2(1+2\delta/(1-a))^2}
 {4((1-\theta)M-3\delta)(\theta b-3\delta)}
 \right]^g .
$$
The log of the bracket minus $4(.27)^2$ is below $-.1$ throughout the parameter rectangle. Since $E\max(1,e^{-\lambda})\le2$,
$$
 ER\le\sum_{g\ge1}\big[e^{-.007g}+2(2g+1)e^{-.1g}\big]<603.
$$
For the numerical upper bound use $e^x\ge1+x$ and monotonicity of $y/(y-1)^2$ for $y>1$.

Now take $s_0\ge0$, $v=\xi/2-s_0$. On a single chain a qualifying hit has
$\ell_j+t_j+R_j/1000\le v$, where $\ell_j=\ell(X^j)$. Group such hits by $h=\lfloor v-\ell_j\rfloor\ge0$. Then
$$
 0\le t_j<h+1,\quad R_j<1000(h+1),\qquad
 h\le u_j+v<2h+2.
$$
Within any one of the at most $h+2$ unit bins of $u_j+v$ the earliest qualifying hit counts each later qualifying hit in that bin with weight at least $e^{-1}$. Consequently, on **every** such chain,
$$
 \sum_{\rm qualifying} e^{\ell_j}
 \le e^v\sum_{h\ge0}e^{-h}(h+2)[1+1000e(h+1)]
 \le e^v\frac{2(1+1000e)}{(1-e^{-1})^3}<22000 e^v.
 \tag{RA5}
$$

The factor replacing the geometric spacing of the uniform-fiber proof is a **modal path**. Let $m$ be the number of zeros of $Y$, and $f_j,g_k$ the mass functions of binomials of lengths $m,n-m$ and common probability $b$. The reference class probability at $(r,j)$ is $f_jg_{r-j}$. If any point is good, both lengths are at least $.1n$. A maximizing pair at distance $r$ is
$$
 j_r=\left\lfloor\frac{(m+1)(r+1)}{n+2}\right\rfloor,\qquad
 k_r=r-j_r .
$$
Indeed the ratio of successive feasible masses is at least one precisely when $(n+2)(j+1)\le(m+1)(r+1)$. The displayed floor is feasible by $0\le r\le n$, and ties are harmless. From $(0,0)$ to $(m,n-m)$ each step increments exactly one coordinate. Charge the origin and steps increasing $j$ to distinct $f_j$ times $\max g$, and the remaining steps to distinct $g_k$ times $\max f$. The single-binomial bound of AR9b gives
$$
 \sum_{r=0}^n\max_j f_j g_{r-j}
 \le \max f+\max g
 \le\frac{4}{\sqrt{.2 n b(1-b)}}<\frac{40}{\sqrt n}.
 \tag{RA6}
$$
If there are no good points, no modal estimate is needed. Multiplying RA5 by the maximum class mass for each $r$, averaging its chain and summing with RA6 gives
$$
 \Pr\big(\xi/2-\ell-t-R/1000\ge s_0,\ {\rm good}\big)
 \le10^6 e^{-s_0}.
$$
Each of $E(-\lambda)_+,E(-\ell)_+$ is at most $1/e$: integrate $z\ln(1/z)\le1/e$ for $0<z<1$ under the respective reference laws. Integrating the capped tail, using RA1 on bad points, and undoing the truncation of $\lambda$ gives
$$
 E[\xi/2-\ell-\lambda]
 \le1+6\ln10+.603+7/2+2/e<20.
$$
Add the two directions to obtain RA2.

For RA3, expanding the four costs gives
$$
 \mathscr L=2n[h(p_0)+h(q_0)]-2H(U,V\mid W)
 +h'(p_0)[E(|U|+|V|)-2np_0]
 +h'(q_0)[E(d_H(U,I)+d_H(V,J))-2nq_0].
$$
The last two contributions are nonpositive under the indicated constraints. Thus the entropy upper bound follows from RA2 with explicit additive constant $20$. Take $W$ constant and $I=C(V), J=C(U)$ from AR1C for the other direction. Its exchangeability and entropy bound also give $\mathscr L\le\ln n+O(1)$. This proves the two matching assertions. The construction is an inner law, not a standalone two-bank archive.

**RA6a (full-depth implication for AR1K).** At the exact root rates and $k=n$, the infimum of $k\mathscr L/(2n)$ under $D_{\rm dec}\le e_*-\gamma$ is $\tfrac12\ln n+O(1)$ for $0<\gamma\le\delta_*$. Indeed AR1C's center reader already achieves error $\le b$, and RA2 is unconditional. For $\delta_*<\gamma\le e_*$ the order instead is $\Theta_\gamma(n)$. Write $z_i$ for the actual conditional flip probability about its specified center. The full-information Bayes error is the mean of $\min(z_i,1-z_i)$, hence at least $b-\operatorname{mean}|z_i-b|$ by the unit Lipschitz bound. Any such reader forces $\operatorname{mean}|z_i-b|\ge\gamma-\delta_*$. Projection onto single sites and Pinsker give $\mathscr L\ge4n(\gamma-\delta_*)^2$; deterministic zero words and zero centers give the linear upper bound. This conclusion is about arbitrary laws at full depth, not the leading constant of the $k=o(n)$ obstruction.

### RA7. An interpolation by superlevel sets
 For a finite background $W$ with nonuniform conditional joint densities, let $s_1>\cdots>s_d>0$ be the distinct positive atom masses at a fixed $W$, and set $s_{d+1}=0$. From an atom of mass $s_i$ draw a label $L=j\ge i$ with probability $(s_j-s_{j+1})/s_i$. Given $L=j$ the law is uniform on the superlevel set of mass at least $s_j$. Let $Z=\sum_{j=1}^d(s_j-s_{j+1})/s_j$. Against the probability vector proportional to those summands, the conditional label likelihood ratio is at most $Z$. Thus
$$
 I(U,V;L\mid W)\le E\ln Z
 \le E\ln\big(1+\ln(s_1/s_d)\big),
$$
the second inequality following by integrating $1/x$ on the intervals between positive masses. Applying the uniform-fiber bound after this refinement, retaining the old center maps, and using the exact information charge in RA0 gives
$$
 \mathscr L/2\ge \ln n-40-E\ln Z.
$$
This may improve RA2 on nearly uniform fibers. It is not needed for RA2 and cannot replace the nonuniform successor argument on arbitrary supports.


### RA8. A finite joint law: the location of calibration information matters

Take two independent fair primary words $S$, an independent iid fair calibration word $Z^n$, an independent public tape $R$, a label $M$ of rate $r$, and true pre-panel records $V_i$ containing $W=(M,R)$. Let $R^+$ include $R$ and any source-independent presentation randomness needed to simulate the primary observations from $S$, with $R^+$ jointly independent of $S,Z^n$. Let $W^+=(M,R^+)$. Require $Z_i-(S,W^+)-V_i$, as in GE1. Define
$$
 J=\frac1n\sum_i I(Z_i;V_i),\qquad
 J_0=\frac1n\sum_i I(Z_i;W),\qquad
 J-J_0=\frac1n\sum_i I(Z_i;V_i\mid W)\ge0 .
$$
Here $J_0$ is what the archive alone tells the deployed reader, not what a simulator could reconstruct with an exposed seed. For the bank endpoints $D_0^+,D_n^+$ at $W^+$ and references $p,q$ in the RA1 rectangle, put
$$
 B_0=h'(p)(p-D_0^+)+h'(q)(q-D_n^+),\qquad
 r_{\rm pair}=2\ln2-h(p)-h(q).
$$
Then every stochastic joint encoder satisfies
$$
 \boxed{\quad
 r-r_{\rm pair}-B_0-J
 \ge\max\left\{0,\ \frac{\ln n-40}{2n},\
                    \frac{\ln n-40}{n}-(J-J_0)\right\}.
 \quad}\tag{RA8}
$$
If $(p,q)$ lie **also** in AR1K's $\gamma$-dependent neighborhood, and the primary reader is simulable from $W^+$ with only the permitted opposite-word probes, independent reader coins, independent side and index and meets AR1K's pathwise depth and error conditions, one can include $c_\gamma\ln(e k_0)/k_0$ in this maximum for $k_0=\min(n,\max(1,k))$. No such condition is needed for the displayed formula. A short record of primary probes may disclose calibration information as well: it is the **additional** information of these records, not the nominal length of the calibration field, that weakens the full-logarithm cut.

**Proof.** Put $\mathscr L^+=\mathscr L(W^+)$ on the residuals of the two words with zero-read predictions and full centers at that background. The two cross-entropy chain rules of GE1 give exactly
$$
 n(r-r_{\rm pair}-B_0)
 =\mathscr L^+/2+H(M\mid S,R^+)+nr-H(M\mid R^+).
$$
Now $H(M\mid S,R^+)\ge nJ$ by the record Markov cut and independence as in GE1. The first two terms of the maximum follow from nonnegativity and RA2, and the depth term from AR1K. To get the third, realize the encoder by a deterministic function of the declared data and independent private noise $E$ (partition a uniform interval by the finite output probabilities). Set $C=(Z^n,E)$. Conditional on $W^+,C$, the primary word pair is uniform on its fiber. Keep the **old** predictions, not new ones. RA0 and RA1 give
$$
 \mathscr L^+/2\ge\ln n-40-I(S;C\mid W^+).
$$
Since $S,C$ are independent given $R^+$ and $M$ is determined given $S,R^+,C$,
$$
 H(M\mid S,R^+)-I(S;C\mid W^+)
 =I(M;C\mid R^+)\ge I(M;Z^n\mid R^+)\ge nJ_0 .
$$
The last step uses independence of the signs, conditional subadditivity, and forgetting the extra tape. Substitute to finish. No actual calibration policy sees this refinement. $\square$

In particular for label-only calibration ($J=J_0$) the full logarithm survives even on a joint stochastic archive. Neither the half nor full converse is a claim of an exact second-order coefficient for every joint service. In the examples that follow, (RA8) complements the depth obstruction, and the new information lower bounds on $J$ can be substituted without charging it twice.


### RA9. A two-sided finite calculation with both moments exact

We strengthen the constructive side of RA3 to the entire RA1 rectangle with explicit constants. The assertion concerns an inner law with specified centers, not a physical archive of the same cardinality.

For every $n\ge2^{16}$ and every $(p,q)$ in the full RA1 rectangle there is a word-swap exchangeable pair $(X,Y)$, with $W$ constant and a deterministic nearest-center map $C$, such that
$$
 E|X|=np,\quad E d_H(X,C(Y))=nq,\quad
 H(X,Y)\ge n[h(p)+h(q)]-\tfrac12\ln n-70. \tag{RA9}
$$
The symmetric statements hold for $Y$. These are specified-center moment equalities, not a claim that the optimal Bayes errors must equal those moments.

**Construction.** Set $R=h(p)-h(q)>.1$ by $h'(p)>1$ and $p-q>.1$, and write $\theta=(p-q)/(1-2q)\in(.12,.13)$, $\alpha=h'(p)$, $\beta=h'(q)$. Take $N=\lfloor2^{-18}\sqrt n\,e^{nR}\rfloor$ independent center words of bias $\theta$. A center $z$ is typical if $m_1=|z|$ satisfies $|m_1-n\theta|\le\sqrt n/2$. Its probability exceeds $1/2$ by Chebyshev since $4\theta(1-\theta)<1/2$. Then $m_0=n-m_1>.8n$ and $m_1>.1n$.

Draw $X$ as a $q$ flip of $z$. Use the two signed bands $\sqrt n/32\le |j-np|\le\sqrt n/16$ for $j=|X|$. For each $j$ let $l^-$ be the greatest integer of parity $j-m_1$ at most $nq+\alpha(j-np)/\beta$ and set $l^+=l^-+2$. In each band take two strips according as the distance $l=d_H(X,z)$ is $l^-$ or $l^+$. In either case the two flip counts are
$$
 d_0=(l+j-m_1)/2,\qquad d_1=(l-j+m_1)/2.
$$
Their deviations from $m_iq$ are bounded by
$$
 \frac{|l-nq|+|j-np|+(1-2q)|m_1-n\theta|}{2}
 \le 5\sqrt n/16+1<.32\sqrt n.
$$
This uses $\alpha/\beta<1$ and $p=q+(1-2q)\theta$; the counts are feasible. For a binomial of length $m$ and count $d$, changing the parameter from $d/m$ to $q$ multiplies its mass by $e^{-mD(d/m\Vert q)}$. At $d/m$ that count is a mode, with mass $\ge1/(4\sqrt m)$ by the variance bound on a radius-$\sqrt m$ interval. The total exponent loss of the independent counts is at most
$$
 \frac{.32^2}{q(1-q)}\left(\frac1{.8}+\frac1{.1}\right)<20
$$
by the Bernoulli quadratic KL upper bound. Thus each $j$ contributes at least $e^{-20}/(16n)$, and each of the four strips has mass at least $e^{-20}/(1024\sqrt n)$ since each band contains at least $\sqrt n/64$ integers.

For a fixed strip word $x$, the ideal posterior of a fresh iid center given the $q$-flip output $x$ has independent coordinates. At the $j>.1n$ ones its error probability $(1-\theta)q/p$ lies in $(.25,.4)$, so the posterior distance mass is at most $11/\sqrt n$ by the single-binomial bound and convolution. At distance $d$ the unconditional center mass relative to that posterior is $e^{-nR+\beta(d-nq)-\alpha(j-np)}$ by Bayes. Summing through $l^+$ gives a rival probability at most
$$
 \frac{11}{\sqrt n}\,e^{-nR}\,\frac{e^{2\beta}}{1-e^{-\beta}}
 < 2^{13}e^{-nR}/\sqrt n
$$
using $e^\beta<16$ and $e^{-\beta}<1/2$. Multiplying by $N$ gives at most $1/32$. Thus, for any fixed typical row, the expected lost fraction of each strip on requiring unique nearest decoding is at most $1/32$. The chance any of its four strips loses more than half is at most $1/4$ by Markov and the union bound. Some deterministic table has at least $N/4$ typical rows retaining all four half-masses.

Choose a uniform row among these rows. For its two lower strips mix their normalized retained laws to set $E[j\mid z]=np$; do the same separately for the two upper strips. The resulting mean distances bracket $nq$, because $l^-\le nq+\alpha(j-np)/\beta<l^+$. Mix these two laws again to obtain exact mean distance $nq$ without changing $E[j\mid z]$. Draw the two words independently from this mixture given the same row. The fixed nearest-center map recovers that row from either word alone. A normalized retained strip of original mass $P_{\rm ret}$ has conditional entropy
$$
 nh(q)+\beta E[l-nq\mid z,\text{retained strip}]+\ln P_{\rm ret}.
$$
Concavity and the two moment equalities give each conditional word entropy at least $nh(q)-20-11\ln2-\tfrac12\ln n$. The row contributes at least $\ln(N/4)\ge nR+\tfrac12\ln n-21\ln2$ **once**. The joint loss is thus at most $\tfrac12\ln n+40+43\ln2<\tfrac12\ln n+70$.

Combining this with RA2 gives
$$
 \ln n-40\le \inf \mathscr L_{p,q}\le\ln n+140,\qquad
 -70\le \max H(X,Y\mid W)-n[h(p)+h(q)]+\tfrac12\ln n\le20
$$
for these lengths, uniformly. The entropy sandwich holds for the original upper constraints or for exact prescribed moments. No simultaneous coordinate-permutation invariance is asserted. These claims concern unrestricted inner laws and do not weaken the larger uniform-fiber charge.

**Full-depth consequence at the entropy roots.** For $d=e_*-\gamma\ge b$, RA2 and the moment construction at $(a,b)$ give RA6a's half-log for $\mathscr L/2$. For $0\le d<b$, first replace the specified centers by Bayes centers, decreasing the costs. Projecting the conditional KLs to single sites, summing by the product comparison and using convexity gives $\mathscr L\ge 2nD(d\Vert b)\ge4n(b-d)^2$, since the mean Bayes error is at most $d$. For fixed $d<b$ this is linear and the all-zero law gives a linear upper bound. Even the endpoint $d=0$ is feasible; $U=V$ equal to one iid bias-$a$ word with identity centers attains $2nD(0\Vert b)$ exactly.

**RA9a (local full-depth consequence).** For a full-depth error cap $d$ let $t=\min(d,q)$ and suppose $(p,t),(p,q)$ are both in the RA1 rectangle. In the AR1K model take the infimum over laws and specified centers admitting some full-depth reader of mean error at most $d$. Then for $n\ge2^{16}$,
$$
 \ln n-40\le \inf \mathscr L_{p,q}-2nD(t\Vert q)\le\ln n+140 . \tag{RA9a}
$$
Indeed, replacing the given centers by full-information Bayes centers cannot increase the cost at $q<1/2$. For these centers let $e$ be the mean error. Changing the reference from $t$ to $q$ changes the cost by exactly $2nD(t\Vert q)+2n[h'(q)-h'(t)](e-t)$. The correction is nonnegative: either $t=q$ or $e\le d=t<q$. Invoke RA2 at $(p,t)$ for the lower side. The exact-moment construction at $(p,t)$ gives the upper side by using its prescribed centers and their reader. This is a full-depth statement; no leading adaptive constant for $k=o(n)$ follows.
