# Selecting a layer pair on a frozen Mixed-NF4 host

The population gain attainable by a site, the gain of a fitted predictor on new examples, and the gain measured on the fitting examples can induce different site orderings. All three results below use squared target loss. The language-head diagnostic has its own units.

## 1. Coherent operator bias and an exact switching surface

**Theorem 1 (conditional variational law).** Fix a checkpoint and a finite set of admissible pairs $i=(s,d)$. Condition on the word or task context $w$. Use centered column variables, $P=\operatorname{Cov}(X\mid w)$, target $t=a_w^\top X$, and tap $Z_s=H_s X+e_s$, with $\operatorname{Cov}(e_s,X\mid w)=0$ and error covariance $R_s$. All these maps and moments may depend on $w$. Write

$$
u_d=BZ_s,\qquad
u_j=(\widetilde F_j(w)+E_j)u_{j-1}+\xi_j,\qquad
\widetilde F_j=F_j+\Delta F_j,\qquad Y=D_w u_L+\nu .
$$

The same $B$ is used for all words, with $\operatorname{rank}B\le r$ and $\|B\|_2\le b$. The frozen errors $\Delta F_j(w)$ are arbitrary joint functions of the checkpoint and the context. The optional jitter $E_j$ and write noise $\xi_j$ have zero conditional means given $w$ and the past, including $X,Z_s$. Given that information, the additive covariance is $Q_j$, the mixed elementwise moments between $E_j$ and $\xi_j$ vanish, and the second-moment operator is a fixed linear map $\mathcal V_j(M)=\mathbb E[E_j M E_j^\top\mid w,\mathrm{past}]$ for deterministic $M$. The read noise is centered, independent conditional on $w$, with covariance $V$. A frozen-only channel sets $\mathcal V_j=0$. These are exact linear-channel assumptions. If the operators are local Jacobians of a nonlinear host, the resulting score describes its linearization.

Write $C_j=\operatorname{Cov}(u_j,X\mid w)$ and $M_j=\operatorname{Cov}(u_j\mid w)$. Then

$$
\begin{aligned}
C_d&=BH_sP,& M_d&=B(H_sPH_s^\top+R_s)B^\top,\\
C_j&=\widetilde F_j C_{j-1},&
M_j&=\widetilde F_j M_{j-1}\widetilde F_j^\top+\mathcal V_j(M_{j-1})+Q_j,\\
c&=D_w C_L a_w,& K&=D_w M_LD_w^\top+V.
\end{aligned} \tag{1}
$$

For a word-aware linear decoder $f=z_w^\top Y$, define $g_i(B,z)=\mathbb E[2tf-f^2]$. The population affine gain after conditional centering and the minimum risk are

$$
G_i=\sup_{B,z}g_i(B,z)=\sup_B\mathbb E_w[c^\top K^\dagger c],
\qquad R^*=\mathbb E[t^2]-\max_iG_i. \tag{2}
$$

**Proof.** Conditional means of all states vanish by induction. In the cross moment with $X$ the centered innovations vanish by conditioning on the past. Expanding the state outer product leaves the propagated state covariance, the conditional jitter operator applied to the preceding random outer product, and $Q_j$. The tower property and linearity give (1). In particular, the first term contains the two mixed $F_j,\Delta F_j$ terms and the quadratic bias term. Their signs and order matter. The propagated cross moment contains the ordered product $\widetilde F_L\cdots\widetilde F_{d+1}$.

At a fixed word, $h\in\ker K$ implies $h^\top Y=0$ almost surely, so $h^\top c=0$. Hence $c\in\operatorname{im}K$. For $z_0=K^\dagger c$ the conditional risk equals

$$
\mathbb E[t^2\mid w]-c^\top K^\dagger c+(z_w-z_0)^\top K(z_w-z_0).
$$

Minimize for each observed word and then optimize the single shared adapter to obtain (2). For finite word support and $V\succ0$ the objective is continuous on the compact rank- and norm-constrained set, so the supremum is attained. The stated gain needs only second moments and optimality among affine decoders. An input-dependent error still random after conditioning on $w$ requires conditioning on sufficient context or computing the actual joint moments. Treating that error as a fixed matrix in (1) would generally give the wrong moments.

### What a shared adapter can compensate

Let $A_w$ and $\widetilde A_w$ be nominal and rounded deterministic maps from the injected state to a specified observation, in identical input coordinates. For nominal $B_0$, exact restoration of the signal map on all inputs means $\widetilde A_w B=A_wB_0$ for every $w$. If the only change is an invertible word-independent factor $T$ immediately downstream of the adapter and before the query projections, then $\widetilde A_w=A_wT$ and $B=T^{-1}B_0$ restores the map. It has the same rank and is feasible whenever $\|T^{-1}B_0\|_2\le b$. For a scalar $T=gI$ the required norm is $\|B_0\|_2/|g|$. Coupling the same subsequent noises and applying the same subsequent transitions gives equality of the entire noisy channel if the state presented to these transitions is restored. Equality of two optimized gains requires the compensation to be feasible for the relevant optima in both directions.

More generally stack the $\widetilde A_w$ vertically into $S$ and the $A_wB_0$ into $J$. Solving $SB=J$ column by column shows that an unrestricted solution exists exactly when $\operatorname{im}J\subseteq\operatorname{im}S$. Equivalently, any linear relation among the rounded rows must hold among the desired rows. Failure rules out **every** shared $B$, regardless of its rank or norm. Projecting any solution columnwise onto $(\ker S)^\perp$ gives $S^\dagger J$ and cannot increase its rank or spectral norm. Thus testing $S^\dagger J$ for equality and for both bounds also decides constrained feasibility. A nonzero commutator can change alignment, but by itself does not decide this solvability test.

Here is a directional failure even with unrestricted word-aware scalar decoders. In an orthonormal basis $u_+,u_-$ take two anchor contexts with rounded observed row directions $u_+^\top,u_-^\top$ and these same desired directions. Exact recovery up to nonzero wordwise scale forces $B$ diagonal in that basis with both diagonal entries nonzero. In a third context with target $u_+^\top X$, let a rounded retained ray be $\cos\theta\,u_++\sin\theta\,u_-$, $0<\theta<\pi/2$. The measured row after $B$ has a nonzero $u_-$ component. No wordwise scalar recovers this target for all $X$. These row directions are realized by projecting onto the indicated lines and reading a fixed direction with nonzero overlap with all three, for example $(u_++u_-)/\sqrt2$. This gives an alignment obstruction distinct from loss of amplitude in a noisy read.

### A repeated rounded key and the early/late boundary

Let $X\sim N(0,I_2)$, $e=(1,0)^\top$, $u_\sigma=(1,\sigma)^\top/\sqrt2$, and $w=(\sigma,h)$ with $\sigma=\pm1$ and $h=0,1$ independent fair choices, independent of $X$. Both $h$ contexts have target $u_\sigma^\top X$. The noiseless tap is $X$, the initial background is zero, $r=2,b=1$, and scalar terminal read noise has variance $N>0$. Denote $P_a=aa^\top$ for unit $a$ and $k_\theta=(\cos\theta,\sin\theta)^\top$. Each projector is a legal zero-write delta transition with unit erasure key perpendicular to its retained ray, $\alpha=\beta=1$.

* Early injection precedes $(1+\zeta)P_{u_\sigma}$, then $P_e$, then $m\ge1$ copies of $P_eP_{k_{h\theta}}$ (right factor first), then a terminal $P_e$ and the read $e^\top$. Here $\zeta$ is independent, centered, with variance $v\ge0$.
* Late injection uses the same tap and enters just before the terminal $P_e$. Thus it bypasses the word-dependent projection, its jitter and all $m$ cycles.
* The nominal relative retained angle on active contexts is $\gamma$ and the rounded angle is $\theta=\gamma+\eta_{\rm nf4}$, with $0\le\gamma\le\theta\le\pi/2$. The exact extension of the original $v=1$ witness has $\gamma=0$. At $\theta=0$ the added $P_e$ factors are idempotent and $h$ is redundant.

One frozen block can produce context-selective angles. For example, use an exactly stored unit block scale and weights with rows $(1,0,0)$ and $(0,a,1)$, where $0<a<1$ lies off the NF4 grid. Padding the block with zeros keeps its scale one. With activation $(1,h\kappa,-h\kappa a)^\top$, the nominal output is $e$. Replacing $a$ by its fixed rounded level $Q(a)$ gives $(1,h\kappa[Q(a)-a])^\top$. Normalizing gives the retained ray at $\tan\theta=\kappa[Q(a)-a]$ for $h=1$ and at zero for $h=0$. A fixed quarter turn supplies the erasure key. This realizes $\gamma=0$, $0<\theta<\pi/2$ without resampling a weight. The scale and activations here are chosen for this existence proof. The numerical angles below parameterize the effective maps. NF4 uses blockwise quantization with a finite grid. [Dettmers et al., QLoRA, §3](https://arxiv.org/abs/2305.14314)

The commutator of $P_e$ and $P_{u_\sigma}$ has spectral norm $1/2$. For $0<\theta<\pi/2$ the active cycle also has $\|P_eP_{k_\theta}-P_{k_\theta}P_e\|_2=|\sin\theta\cos\theta|$, by its two skew off-diagonal entries. On the returned line each cycle multiplies amplitude by $\cos^2\theta$. Put

$$
q=\cos^{4m}\theta,\qquad A_0=1,\quad A_1=\sqrt q .
$$

Thus the early noiseless signal row is $A_h u_\sigma^\top B/\sqrt2$. For $\gamma=0$, restoring the nominal rows with any shared matrix would require $u_\sigma^\top B=u_\sigma^\top$ and $\sqrt q\,u_\sigma^\top B=u_\sigma^\top$ for the same $\sigma$. This is impossible for $q<1$. More generally two distinct nominal and rounded cycle gains on $h=1$ are incompatible with the fixed $h=0$ row. A decoder knowing $h$ can divide a nonzero amplitude out of a noiseless scalar. In a noisy read this also amplifies the read noise.

**Exact gains.** For early injection at $(\sigma,h)$ put $p=A_h^2\|B^\top u_\sigma\|^2/2$. Its scalar variance is $(1+v)p+N$. Its squared covariance with the target is at most $p$ by Cauchy–Schwarz. The function $p/[(1+v)p+N]$ increases with $p$, and $p\le A_h^2/2$. The identity adapter attains both bounds on every word, including a possible erased row. For late injection the signal row is $e^\top B$. Averaging its two squared covariances over the orthonormal targets gives $\|B^\top e\|^2/2$, and the read variance is $\|B^\top e\|^2+N$. Maximizing at norm one proves

$$
E=G_{\rm early}=\tfrac12\left[\frac1{1+v+2N}+
\frac q{(1+v)q+2N}\right],\qquad
L=G_{\rm late}=\frac1{2(1+N)} . \tag{3}
$$

Let $C=1+2N+2N^2$. Multiplying $E-L$ by $2(1+N)(1+v+2N)((1+v)q+2N)>0$ gives

$$
D(q,v)=Cq-2N^2-2Nv-qv^2 .
$$

It is strictly decreasing on $v\ge0$. Solving the quadratic and rationalizing gives a single formula including $q=0$,

$$
v_*(q,N)=\frac{Cq-2N^2}
 {N+\sqrt{N^2(1-q)^2+(1+N)^2q^2}}. \tag{4}
$$

For $q>0$ this is the larger of two roots, of which the smaller is negative. For $q=0$ the polynomial is linear and (4) gives $-N$. On $v\ge0$, early wins exactly for $v<v_*$, ties at $v=v_*$, and loses for $v>v_*$. At $q=1$, $D=(1-v)(1+v+2N)$ and $v_*=1$. For $q<1$, $D(q,1)=2N(1+N)(q-1)<0$, so $v_*<1$. For two positive angles with $\gamma<\gamma+\eta_{\rm nf4}\le\pi/2$, (3) is strictly smaller for the rounded angle at every fixed $v$, since the gain of the active context increases strictly in $q$.

At $v=0$ late strictly wins precisely when

$$
q<q_c=\frac{2N^2}{1+2N+2N^2},\qquad
\theta>\arccos(q_c^{1/(4m)}). \tag{5}
$$

For $0<\theta<\pi/2$ the first integer horizon with a strict late win is $\lfloor\log q_c/(4\log\cos\theta)\rfloor+1$. Equality gives a tie. For $N=1/2$, $\gamma=0$, $\eta_{\rm nf4}=\pi/6$, we have $q_c=1/5$, $q=(3/4)^{2m}$ and the first strict flip occurs at $m=3$. This threshold belongs to the specified pair of channels and matched resource budget.

## 2. Pure-text KL and question-suffix diagnostics

**Theorem 2 (hard-gate blindness).** Compare a candidate to the adapter-disabled version of the *same frozen host*, with the same preprocessing, initial state, cache semantics and language head. Suppose all candidate-dependent changes to the forward pass enter through gated writes $m_t b_{i,B}$, including any changes to persistent state. On every pure-text stream and every admissible history let $m_t=0$ at all positions. Then, at any finite horizon,

$$
D_{\rm KL}(P_{\rm off}^{\rm text}\|P_{i,B}^{\rm text})=0
$$

for every pair and adapter. This conclusion also holds between any two candidates. On prefixed tasks, the corresponding question-token distributions and held-out target risks can differ across sites.

**Proof.** Fix a token history. Induct on the forward pass, including the cache in the state. Applying the frozen transition and a zero residual to equal preceding states yields equal next states. The resulting next-token laws coincide. With stochastic host operations couple both evaluations using the same randomness to get equality in law. Multiplying identical conditional probabilities gives identical sequence probabilities. Equivalently the chain KL is the sum of zero expected conditional KLs. Pure-text KL therefore has the same value on all candidates. Changing host precision in the reference would add a separate source of drift.

For a task diagnostic compare matched, teacher-forced histories after an actual prefix. With finite vocabulary, softmax probabilities are invariant to a common logit offset. This motivates centered logit differences, binary logit contrasts, or conditional KL. A disabled rounded host measures the effect of a routed prefix. A full-precision host with the same adapter measures the effect of rounding. In a two-class head with logits $(y,0)$ use the squared difference of contrasts. In (3) take $B=I$, $v=0$, and write the physical state only on the prefix. The stored state propagates while all question-position writes are gated off. With noiseless language contrasts and disabled contrast zero, the expected squared contrast changes on a question read are $(1+q)/4$ (early) and $1$ (late), by the row norms above. Comparing the same early write at $\gamma=0$ against its rounded version gives $(1-\sqrt q)^2/4$, whereas the late row is identical on both precision settings.

The separate target read retains its independent noise $N$. The optimal target risks are $1-E$ and $1-L$, different whenever $v\ne v_*(q,N)$. For a concrete cross-validation procedure fix $B=I$, fit one scalar slope per word from training-only cross and second moments, and evaluate squared prediction loss on independent examples. The population read variances are at least $N>0$. For finite words of positive mass, training moments converge almost surely to their population values, so the slopes converge to $c/K$ (also with a ridge tending to zero). Independent validation moments converge too. Substituting these limits in the quadratic loss gives $1-E$ and $1-L$. For a fixed number of folds the same argument applies foldwise and hence to their average. A positive gap is separated with probability tending to one as fold sizes grow. At finite size Theorem 3 controls comparison of fitted rules. The example gives larger disabled-to-enabled drift and smaller target risk for the late site when $q<q_c$ and $v=0$.

## 3. In-sample inflation and selection on an independent fold

**Theorem 3(a) (exact null inflation).** Use known zero population means, no fitted intercept, $n$ independent examples, design $U\in\mathbb R^{n\times p}$ with i.i.d. standard Gaussian entries and target vector $T$ independent of $U$, with $\mathbb E[TT^\top]=\sigma_t^2 I_n$. Assume $n,p\ge1$ and $\sigma_t^2>0$. A ridgeless plug-in estimate maximizes the empirical gain over linear coefficients. For the orthogonal projector $\Pi_U$ onto the column space,

$$
\widehat G_{\rm plug}
=\widehat c^\top\widehat K^\dagger\widehat c
=\frac1n T^\top\Pi_U T,\qquad
\mathbb E[\widehat G_{\rm plug}\mid U]
=\frac{\min(p,n)}n\,\sigma_t^2 \quad\text{almost surely}. \tag{6}
$$

The population linear gain is zero. This is finite-sample projection geometry, including at the interpolation threshold $p=n$.

**Proof.** Set $\widehat c=U^\top T/n$, $\widehat K=U^\top U/n$. Minimizing the residual norm $\|T-U\beta\|^2$ projects onto $\operatorname{im}U$. Subtracting that minimum from $\|T\|^2$, or applying a singular value decomposition, gives (6). Given $U$, the quadratic form has expectation $\operatorname{tr}(\Pi_U\mathbb E[TT^\top\mid U])=\sigma_t^2\operatorname{rank}U$. In fact $\Pi_U=LL^\top$ for an orthonormal basis matrix $L$ of the column space, and its trace is the sum of the squared lengths of the basis vectors. A leading square minor of size $\min(p,n)$ has a determinant polynomial nonzero at the identity. Its zero set has Gaussian measure zero, so the rank is maximal almost surely. Population cross-covariance is zero. If one estimates an intercept or centers within the dev fold, the projection acts on a different space and the degrees of freedom must be adjusted.

**Strict mis-selection with shared labels.** On each example take $t,e$ independent uniform signs. A signal tap is $x=t(1+a e)$, $0<a<1$. Independent null taps have standard Gaussian coordinates, each independent of both signs. All sites predict the **same** $t$. The signal has $\mathbb E[tx]=1$, $\mathbb E[x^2]=1+a^2$, hence $G_*=1/(1+a^2)>0$ and effective linear SNR $1/a^2$. For any null with $p\ge n$, (6) equals $\|T\|^2/n=1$ almost surely. The one-coordinate signal attains 1 on the fold only if the sample columns $x$ and $T$ are collinear, which requires all $e$ to be identical. Thus a plug-in maximizer selects a null with probability at least $1-2^{1-n}$. All wide nulls tie in exact arithmetic.

This witness is feasible with a shared adapter of rank one and norm bound one, a scalar read and one context. Any coefficient $\beta\ne0$ can be realized as a row $B=\beta^\top/\|\beta\|_2$ with decoder $z=\|\beta\|_2$. The zero coefficient uses $z=0$. The null taps have $H_s=0$ and the signal tap has $H_s=1$ with uncorrelated tap error $a t e$. The fitting freedom here is the choice of a direction among $p$ coordinates, even though the transmitted value is a scalar.

### Fit on one fold and evaluate risk reduction on another

**Theorem 3(b) (conditional unbiasedness and oracle regret).** Prespecify $M=|\mathcal D|$ admissible pairs. Draw $n_1+n_2$ i.i.d. examples and partition them independently of their values into folds of sizes $n_1,n_2$. The candidates may share the same examples within each fold. On fold 1 fit a feasible $\widehat B_i$ and a word-aware decoder $\widehat z_i$ with ridge $\lambda>0$. For example, minimize empirical squared loss plus $\lambda\sum_w\|z_w\|^2$ over feasible $B$ and finite word support. A fixed measurable tie rule or training-only fitting algorithm suffices. All normalization, hyperparameter tuning and decoder fitting are included in $\mathcal F_1$, the training information independent of fold 2. For the rank-one example, optimizing the normalized row gives exactly ordinary ridge in $\beta$ with penalty $\lambda\|\beta\|^2$.

On fold 2 form paired baseline-minus-fitted losses with $f_i=\widehat z_{i,w}^\top Y_i(\widehat B_i)$. In centered coordinates the baseline prediction is zero. Set

$$
S_i(t,f_i)=t^2-(t-f_i)^2=2tf_i-f_i^2,\quad
\widehat G_i=\frac1{n_2}\sum_{k\in 2} S_{ik},\quad
\widetilde G_i=g_i(\widehat B_i,\widehat z_i).
$$

Each site score satisfies

$$
\mathbb E[\widehat G_i\mid\mathcal F_1]=\widetilde G_i
=\mathbb E_w[2\widehat z_{i,w}^\top c-\widehat z_{i,w}^\top K\widehat z_{i,w}\mid\mathcal F_1]\le G_i. \tag{7}
$$

**Proof.** Conditional on $\mathcal F_1$ the predictor is fixed, and an evaluation example has the fresh population law. Take the expectation of each term and apply (1)–(2). At $\widehat z=0$ every score is zero. At any pure-noise site with $c(w,B)=0$ for all admissible $B$ and almost every $w$, (7) is $-\mathbb E[f_i^2\mid\mathcal F_1]\le0$. This includes $H_s=0$ under the channel hypotheses. An individual validation score can be positive, and maximizing over validation scores can introduce selection optimism. Unbiasedness is for each fitted rule before selection.

If the mean prediction or other baseline must be learned, freeze it on fold 1 and evaluate the actual difference of its loss and the candidate's loss. Conditional unbiasedness then holds for those two deployed rules. Estimating a validation-set covariance by re-centering with validation labels would change (7).

**Uniform deviations.** All moment assumptions below are conditional on training, for a fresh independent example. They allow dependence across candidates on the same example.

1. Suppose $\mathbb E[t^4]\le A^4$ and $\max_i\mathbb E[f_i^4]\le B_4^4$. Then $\operatorname{Var}(S_i)\le 8A^2B_4^2+2B_4^4=:W$, by $(a+b)^2\le2a^2+2b^2$ and Cauchy–Schwarz. Chebyshev for each sample mean and a union bound give simultaneous error $\max_i|\widehat G_i-\widetilde G_i|\le\varepsilon_4=\sqrt{MW/(\alpha n_2)}$ with probability at least $1-\alpha$.
2. Under sub-Gaussian tails assume $\mathbb E\exp(t^2/A^2)\le2$ and $\mathbb E\exp(f_i^2/B_\psi^2)\le2$ uniformly with positive scales. Let $K_0=2AB_\psi+B_\psi^2$, $L_0=2K_0$, and $x=\log(2M/\alpha)$. With the same probability a valid radius is

   $$
   \varepsilon_\psi=2L_0\sqrt{2x/n_2}+L_0 x/n_2. \tag{8}
   $$

   Indeed $|S_i|\le AB_\psi(t^2/A^2)+(AB_\psi+B_\psi^2) f_i^2/B_\psi^2$. Convexity of the exponential at weights summing to one gives $\mathbb E\exp(|S_i|/K_0)\le2$. Writing $Z=S_i-\widetilde G_i$, Jensen and Cauchy–Schwarz give $\mathbb E\exp(|Z|/L_0)\le2$. Consequently $\mathbb E|Z|^k\le2 k!L_0^k$. Since $\mathbb EZ=0$, expansion at $|s|<1/L_0$ gives $\log\mathbb E e^{sZ}\le 2L_0^2s^2/(1-L_0|s|)$. For $n_2$ independent draws the log moment bound is multiplied by $n_2$. Apply Markov's inequality to each sign at $s=\sqrt{x}/[L_0(\sqrt{2n_2}+\sqrt{x})]$ to get a two-sided tail at most $2e^{-x}$ at (8), then sum over $M$. Bounded targets and bounded fitted outputs also satisfy this hypothesis with appropriate scales. A fourth-moment bound alone gives the first radius for the ordinary unbiased mean.

Let $i^*\in\arg\max_iG_i$, $\hat i\in\arg\max_i\widehat G_i$ and $\Delta_* = G_{i^*}-\widetilde G_{i^*}\ge0$. On either uniform event of radius $\varepsilon$,

$$
0\le G_{i^*}-G_{\hat i}
\le G_{i^*}-\widetilde G_{\hat i}
\le \Delta_*+2\varepsilon. \tag{9}
$$

Indeed $\widetilde G_{i^*}\le\widehat G_{i^*}+\varepsilon\le\widehat G_{\hat i}+\varepsilon\le\widetilde G_{\hat i}+2\varepsilon$. Comparing instead to $\max_i\widetilde G_i$ gives fitted-rule regret at most $2\varepsilon$. Site-specific radii replace the last term in (9) by $\varepsilon_{i^*}+\varepsilon_{\hat i}$. A gap from $G_{i^*}$ to every suboptimal site's oracle gain strictly larger than the bound guarantees selection of an optimal site. The fit deficit includes the finite training fold, ridge shrinkage, and any error in optimizing the adapter. Even an infinite evaluation fold cannot repair a predictor discarded by the fit procedure.

For fixed $K_{\rm fold}$-fold cross-fitting, each validation fold is independent of its own training complement. Apply the per-fold conditional bound at failure probability $\alpha/K_{\rm fold}$ and take the union **unconditionally**. The average validation score is within the average of these radii of the average fresh-example gains of the fold-specific predictors. Inequality (9) then applies to these averaged gains. This argument tolerates overlapping training folds. A predictor refitted after selection has its own risk and requires fresh evaluation for an unbiased performance report.

### A computable bound for the high-dimensional witness

The following specialization makes (9) directly testable in a regime with more coordinates than validation examples. Conditional on fold 1, let $k$ be the signal ridge coefficient and $u=\|\widehat\beta\|_2$ for a null. Write $x_0=\log(2M/\alpha)$. Uniformly across the same $M$ sites, valid individual radii are

$$
\begin{aligned}
\varepsilon_{\rm sig}&=|2ak(1-k)|\sqrt{2x_0/n_2},\\
\varepsilon_{\rm null}(u)&=2\sqrt{(u^4+2u^2)x_0/n_2}+2u^2x_0/n_2 .
\end{aligned} \tag{10}
$$

**Proof.** Signal predictions are $kt(1+ae)$. The single-example score is $2k-(1+a^2)k^2+2ak(1-k)e$. Since $\mathbb E e^{se}=\cosh s\le e^{s^2/2}$, the first bound follows by the exponential Markov inequality. For a null, $g=tf$ has law $N(0,u^2)$ and $f^2=g^2$. The centered score is $Z=2g-g^2+u^2$. Completing the square in the Gaussian density yields

$$
\log\mathbb E e^{sZ}
=su^2-\tfrac12\log(1+2su^2)+\frac{2s^2u^2}{1+2su^2}
\le \frac{s^2(u^4+2u^2)}{1-2|s|u^2}.
$$

The inequality uses $y-\log(1+y)\le y^2/[2(1-|y|)]$ for $|y|<1$, obtained by bounding each power-series term of degree at least two. For $u>0$, write $A_0'=u^4+2u^2$, $b_0=2u^2$. Apply Markov to the sum with $s=\sqrt{x_0}/(\sqrt{n_2 A_0'}+b_0\sqrt{x_0})$ and to its negative. The tail at (10) is at most $2e^{-x_0}$. For $u=0$ the score is identically zero. A union bound completes the proof.

The clean fit deficit is exactly $(1+a^2)(k-1/(1+a^2))^2$, computable here because the population law is specified. Its dependence on $n_1$ can also be bounded before fitting. Writing $\bar e$ for the first fold's sign average, ridge gives $k=(1+a\bar e)/(1+a^2+2a\bar e+\lambda)$. With probability at least $1-\alpha_1$ we have $|\bar e|\le h=\min(1,\sqrt{2\log(2/\alpha_1)/n_1})$. Subtract the oracle coefficient and use $1+a^2+2a\bar e\ge(1-a)^2$ to obtain

$$
\Delta_*\le
\frac{[\lambda+a(1-a^2)h]^2}{(1+a^2)[(1-a)^2+\lambda]^2}.
$$

Combining this training event with (10) gives (9) with probability at least $1-\alpha_1-\alpha$. The numerical witness uses the exact conditional deficit and (10). Actual checkpoint applications need defensible bounds on fitted prediction moments, or enough independent data to estimate performance with stated uncertainty. A simulator's known $\Delta_*$ is unavailable from a single real validation score.
