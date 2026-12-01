# When a shared routing bit should trigger a switch

## Experiment, actions and information

An encoder sees old evidence $Z$, writes one of $L=2^b$ messages, and loses access to $Z$. A decoder then takes an action. Write $U_a$ for the integrable utility of action $a$, and $s_a(Z)=E[U_a\mid Z]$. For a finite action set, ties can always be broken by the smallest index. With a fixed reference action $a_0$, its accuracy or expected utility is $\mathcal A_0=E U_{a_0}$. “Oracle” here means an observer of **all realized potential utilities**, with value $E\max_a U_a$. The best old-evidence observer has value $E\max_a s_a$. The tower property and pointwise domination put the latter below the oracle. The difference can be strict even with unlimited cache.

Two experiments use these definitions.

* In direct selection there are $m$ physical windows and the decoder returns one index. Window 1 is the best fixed choice in the population model, with $\mu_1>\mu_2\ge\cdots\ge\mu_m$, $\mu_j=E U_j$.
* In the frozen Stage 9B panel there are **four late queries**, each with two physical actions. A message specifies a **row** $r\in\{0,1\}^4$. For independent query $J$ with weights $\pi_j$, its score is $s_r(Z)=\sum_j\pi_j E[U_{j,r_j}\mid Z]$. Only the selected row index survives before $J$ is revealed. The fixed row was fitted separately per capture on training data. Conditional on that fit, its test utility is a valid paired comparator even when a different row has higher population utility. A test oracle sees the realized payoffs and gets $\sum_j\pi_j E\max_{a=0,1} U_{j,a}$.

Q1 established a finite-codebook envelope for the second geometry. Its antipodal result uses sign/phase symmetry, and its $m^{-1/2}$ asymptotics average over an increasing number of equal-weight queries. Its Model A also has a continuous phase action and cosine utility. Those hypotheses do not follow from the presence of four windows or queries in a recording. The Q1 proofs in this revision are split between [Model A](../u1_shared_evidence/MODEL_A.md) and [Model B](../u1_shared_evidence/MODEL_B.md).

## Theorem 1. A calibrated plateau and a strict loss from switching

**Two windows.** Let marginal utilities have common variance $\sigma_u^2>0$, correlation $\rho_{\rm win}<1$, and jointly Gaussian law. Write $D=U_2-U_1$, $E D=-\delta<0$, and $v=\operatorname{Var}D=2(1-\rho_{\rm win})\sigma_u^2>0$, by bilinearity of covariance. Observe $Y=D+\varepsilon$, with independent $\varepsilon\sim N(0,\sigma_e^2)$. More generally the following regression expressions hold for jointly Gaussian $D,Y$ with $E Y=-\delta$, $\sigma_Y>0$, and positive slope $\beta=\operatorname{Cov}(D,Y)/\sigma_Y^2$. Define

$$
W=(Y+\delta)/\sigma_Y,\qquad a=\beta\sigma_Y,\qquad
M=E[D\mid Y]=-\delta+aW,\qquad W\sim N(0,1).
$$

Indeed $D+\delta-\beta(Y+\delta)$ is centered Gaussian and uncorrelated with $Y$, hence independent of $Y$, also in the degenerate residual case. In the additive model $\sigma_Y^2=v+\sigma_e^2$, $\beta=v/(v+\sigma_e^2)$ and $a=v/\sqrt{v+\sigma_e^2}$. Gaussian utilities are real-valued scores. A bounded accuracy model is given in the numerical section.

**(a) Median plateau.** For cells $W\le0,W>0$, the conditional advantages of switching are

$$
d_-=-\delta-a\sqrt{2/\pi},\qquad d_+=-\delta+a\sqrt{2/\pi}.
$$

Both cells have mass $1/2$, and $\int_0^\infty w\phi(w)\,dw=\phi(0)$, where $\phi,\Phi$ denote the standard normal density and cdf. Thus the optimal gain for this code is $\frac12(d_-)_++\frac12(d_+)_+=\frac12(a\sqrt{2/\pi}-\delta)_+$. The gain is **exactly zero** on the closed half-line $\delta\ge a\sqrt{2/\pi}$. At equality either action is optimal on the upper cell. Our tie convention keeps the fixed action. In fact for every half-mass event $B$ measurable from $Y$,
$W(\mathbf1_B-\mathbf1_{\{W>0\}})\le0$ pointwise. Hence $E[M\mid B]\le d_+$, also for its complement. This proves the same dead zone for every equal-mass binary partition of this observation. Equal-mass coding alone makes no such assertion about a richer observation with a different posterior.

The oracle's gain is

$$
E D_+=\sqrt v\,\phi(\delta/\sqrt v)-\delta\Phi(-\delta/\sqrt v)>0.
$$

Integration over $D>0$ gives the formula, and the positive Gaussian density there gives strictness. Oracle headroom therefore persists on the entire plateau. A stronger example of the information gap is independent $Z$ and $D$, with $P(D>0)>0$ and $E D<0$. Then no code at any rate gains anything despite this oracle headroom.

**(b) A mismatched decoder.** For a policy switching on $B$, the gain is exactly

$$
g(B)=E[D\mathbf1_B]=E[M\mathbf1_B]=P(B)E[D\mid B]\quad(P(B)>0).
$$

It is strictly negative precisely when the signed integral over all switches is negative. Switching on even one bad subset need not outweigh gains elsewhere. A decoder which treats centered innovations as equal-prior evidence and always switches in the upper median cell has gain $(a\sqrt{2/\pi}-\delta)/2$. It is strictly worse than the fixed window throughout the **open** dead zone. For a standardized threshold $B_t=\{W>t\}$,

$$
g(t)=a\phi(t)-\delta\Phi(-t),\qquad
g(t)<0\ \Longleftrightarrow\ \delta>a\,\phi(t)/\Phi(-t).
$$

A plug-in decoder with positive fitted scale $\hat a$ and fitted penalty $\hat\delta$ uses $t=\hat\delta/\hat a$ when the centering is correct. This inequality specifies exactly when its mismatch makes $\mathcal A_{\rm mis}<\mathcal A_0<\mathcal A_{\rm oracle}$. A nonzero parameter error alone is insufficient. For example, a sufficiently small perturbation of a strictly profitable threshold preserves positive gain by continuity.

For equal-probability $L=2^b$ Gaussian bins, write $t_k=\Phi^{-1}(k/L)$, $t_0=-\infty,t_L=\infty$. Bin $k$ has advantage $d_k=-\delta+aL[\phi(t_{k-1})-\phi(t_k)]$. The integral of $w\phi(w)$ proves this identity, and monotonicity in $w$ orders the $d_k$. The optimal decoder for these fixed bins has gain $L^{-1}\sum_k(d_k)_+$. It lies on a plateau iff $\delta\ge aL\phi(t_{L-1})$. A decoder that switches in all upper-half bins at *every* $b\ge1$ has exactly the median policy's gain, even with extra messages. For arbitrary occupied bins and a selected switch set $I$, the necessary and sufficient loss condition is $\sum_{k\in I}P(C=k)d_k<0$. Thus calibrated finite binning by itself cannot give a negative population value when the decoder is free to keep the reference.

**Correlation.** At fixed $\delta,\sigma_u,\sigma_e$, increasing $\rho_{\rm win}$ decreases $\sqrt v$ and $a$, since $d[v/\sqrt{v+\sigma_e^2}]/dv=(v/2+\sigma_e^2)/(v+\sigma_e^2)^{3/2}>0$. It increases both the oracle-normalized margin $\delta/\sqrt v$ and the observable margin $\delta/a$. At $\rho_{\rm win}=1$ the nondegeneracy assumption fails and there is no oracle switch if $\delta>0$. This comparison holds at matched marginal variance, margin and observation noise. Temporal spacing and carrier separation motivate measuring these quantities on SDR and OFDM. They do not specify their ordering. In particular, correlation of complex channel samples need not equal correlation of window utilities.

**More windows and phase-invariant evidence.** Let $V_j=s_j-\mu_j$ for integrable utilities and any evidence, including rotation-invariant moduli or pilot-relative phase features of a correlated complex channel. For every occupied cell $C=k$,

$$
E[U_j-U_1\mid C=k]=-(\mu_1-\mu_j)+E[V_j-V_1\mid C=k].
$$

Maximizing over $j$ cell by cell shows that the optimal fixed-partition gain is zero iff **all** these quantities are nonpositive for every challenger and occupied cell. The realized gain of prescribing challenger $j(k)$ is the mass-weighted sum of its cell advantages. This proves the multi-window plateau and strict loss criterion without assuming independent windows. The oracle has strict gain iff $P(\max_{j\ge2}U_j>U_1)>0$. In a late-query experiment use rows as actions in the same proof.

## Theorem 2. Optimal finite messages and the rare-switch law

**Exact codebook variational principle.** For finite action set $\mathcal D$ and $L=2^b$,

$$
\mathcal A_b^*=\max_{\substack{\varnothing\ne R\subseteq\mathcal D\\ |R|\le L}}
             E\,\max_{r\in R}s_r(Z).
$$

Indeed each decoder supplies a list $R$ of at most $L$ actions. Its realized conditional score is bounded pointwise by that envelope. The encoder sending a maximizing list index attains it measurably, and finiteness gives an optimal list. Randomization cannot improve the maximum of conditional expectations. Conversely, for a fixed partition the decoder on each occupied cell maximizes $E[U_r\mid C]$. A jointly optimal solution satisfies both conditions. The global maximization over lists is necessary in general. If protocol requires the baseline to be a decodable row, impose $a_0\in R$ in the displayed maximum. The unrestricted optimum may omit it.

**Binary decision.** Let $M=E[D\mid Z]$ with $D=U_2-U_1$. For any binary code $C$, the best decoded gain is

$$
\sum_{c=0,1} \big(E[M\mathbf1_{\{C=c\}}]\big)_+
\ \le\ \sum_{c=0,1} E[M_+\mathbf1_{\{C=c\}}]=E M_+ .
$$

This also defines the contribution of empty cells. For each cell write $P_c=E[M_+\mathbf1_c]$, $N_c=E[(-M)_+\mathbf1_c]$. The exact loss to coarsening is $\sum_c(P_c-(P_c-N_c)_+)=\sum_c\min(P_c,N_c)$. Equality holds precisely when no occupied cell mixes strictly positive and strictly negative posterior advantages on sets of positive measure. Thus $C^*=\mathbf1_{\{M>0\}}$ attains the full old-evidence value with one bit. With both signs present and no atom at zero, this partition is unique up to null sets and relabeling. A positive prior margin alone neither guarantees both signs nor excludes an equal-mass optimum for general distributions. For example, posterior advantages $+1,-2$ with probability $1/2$ each give a negative prior mean and a perfectly optimal equal split.

In the nondegenerate Gaussian model the boundary is $M=0$. In different coordinates this is

$$
W_*=\frac{\delta}{a},\qquad Y_*=-\delta+\frac{\delta}{\beta}.
$$

The raw observation threshold equals zero when $\beta=1$. The **posterior score** threshold is always zero. Since $g'(t)=\phi(t)(\delta-at)$, the unique optimal threshold is $t_*=\delta/a$, and

$$
P(C^*=1)=\Phi(-\delta/a),\qquad
\boxed{\Delta G_1^*=a\phi(\delta/a)-\delta\Phi(-\delta/a)>0.}
$$

The strict inequality follows also by integrating $(aw-\delta)\phi(w)$ on $w>\delta/a$. For every finite $\delta>0,a>0$ the optimal mass is strictly less than half. It approaches half as $\delta/a\downarrow0$ and becomes small when $\delta/a$ is large. In the latter regime $x=\delta/a$, the substitution $w=x+u/x$ gives $g(t_*)=a\phi(x)x^{-2}\int_0^\infty u e^{-u-u^2/(2x^2)}\,du\sim a\phi(x)/x^2$ by domination. Positive population gain can therefore be much smaller than one additional correct decision in a finite test.

**What an extra bit can encode.** For two actions, any refinement respecting the sign boundary remains optimal. After one bit there is no additional routing gain and no compulsory density of bins near the boundary. For many actions the relevant boundaries are $s_r=s_h$ between retained rows that can win. The value of adding a new row $j$ to a fixed list $R$ is exactly $E[(s_j-\max_{r\in R}s_r)_+]$. This measures the probability *and size* of improvements over existing choices, irrespective of prior mass. Selecting all rows jointly solves the allocation problem. For $m$ direct actions $2^b\ge m$ suffices for full old-evidence performance. For four late binary queries there are up to $2^4=16$ distinct rows.

For general $m>2$, the bit $\mathbf1_{\{\max_{j\ge2}(s_j-s_1)>0\}}$ tells whether *some* challenger beats window 1. It supplies the complete action only when the decoder can identify a maximizing challenger on that cell, e.g. a single common winner or legitimate side information available under the protocol. If one keeps window 1 and one fixed challenger, the exact optimum is $\max_{j\ge2}E[(s_j-s_1)_+]$ above baseline. The following observable three-state example shows what the union bit loses.

| Probability | $U_1$ | $U_2$ | $U_3$ |
|---:|---:|---:|---:|
| .6 | .5 | 0 | 0 |
| .2 | .5 | 1 | 0 |
| .2 | .5 | 0 | 1 |

The fixed value is .5. On the union cell each alternative averages .5, so the union bit earns .5 even with optimal decoding. A bit naming the event that window 2 wins earns .6, and so does a bit singling out window 3. These pairs are globally optimal since the remaining pair $\{2,3\}$ earns .4. Two bits can identify the winner and earn .7. With four late queries a legal one-bit gate compares **two entire rows** using their query-averaged posterior difference, including the prior offsets. Per-query independent flags consume extra bits.

### A margin-calibrated threshold with finite-training protection

Use separate fitting and calibration acquisitions, with calibration units independent and drawn from the deployment law conditional on the fit. On the fitting split freeze the fixed window or row, the challenger row, and estimates of margin, centering and positive predictive slope $\hat\delta,\hat m,\hat\beta$. Relabel the two rows so the fitted reference is favored, or truncate the fitted margin at zero. For a finite, pilot-chosen list of $L_t$ candidate policies, shrink the evidence slope by $0<\kappa\le1$ and require a safety margin $\lambda\ge0$. The raw candidate threshold is

$$
\tau_{\kappa,\lambda}=\hat m+\frac{\max(0,\hat\delta)+\lambda}{\kappa\hat\beta}.
$$

If the fitted slope is nonpositive use the fixed row. Multiple challenger rows may be included as separate candidates provided the deployed winner uses only its allowed two rows. On $n$ independent calibration units, evaluate the paired gain $X_{i\ell}\in[-B,B]$ of each candidate against the frozen reference, with mean $g_\ell$ and average $\bar X_\ell$. One unit can be the average over a whole acquisition. Candidate gains on the same unit may be dependent. Let $h=B\sqrt{2\log(2L_t/\eta)/n}$, $0<\eta<1$. Pick a maximizer of $\bar X_\ell$ and set $\hat\tau_{\rm cal}$ to its threshold if $\bar X_\ell>h$, otherwise to $+\infty$.

**Guarantee.** With probability at least $1-\eta$, $g(\hat\tau_{\rm cal})\ge0$ and $g(\hat\tau_{\rm cal})\ge \max(0,\max_\ell g_\ell)-2h$. Indeed the bounded-mean Hoeffding bound and a union bound give $|\bar X_\ell-g_\ell|\le h$ simultaneously. An accepted candidate has positive true gain on this event. If none passes, even the best true gain is at most $2h$. Moreover, include the exact zero policy in the deviations. Since every accepted empirical gain is positive,

$$
E_{\rm train}g(\hat\tau_{\rm cal})\ge
-E\max\big(0,\max_\ell(\bar X_\ell-g_\ell)\big)
\ge -B\sqrt{2\log(L_t+1)/n}.
$$

For the last step, each centered average has exponential moment at most $\exp(t^2 B^2/(2n))$ by the bounded-variable mgf inequality. Upper-bound the exponential of the maximum by the sum of $L_t+1$ exponentials, take logs, divide by $t>0$ and minimize. This gives the requested unconditional $O(n_{\rm train}^{-1/2})$ deficit for fixed list size and a fixed calibration fraction of independent training units. It requires observable paired rewards or valid bounded unbiased estimates. For unbounded Gaussian validation scores one needs a valid tail bound for each policy payoff instead. Reusing the held-out acquisitions for selection, counting overlapping windows as independent, or changing the deployment law breaks this guarantee.

## Theorem 3. Exact resolution of an acquisition-level sign-flip test

### Null, statistic and endpoint

For an arm let $D_g$ be its paired gain over the fixed policy on acquisition $g$. Compute one number per independent acquisition, keeping dependent queries and repeated observations together. Set $x_g=w_gD_g$ for prespecified nonnegative weights and $T=\sum_g x_g$. Dividing by a fixed positive normalizer has no effect. Condition on training and design information used to choose the policy and weights. Under the test null, require the vector of differences to be invariant in law under every coordinatewise sign change. Independent distributions symmetric about zero suffice, as does an appropriate paired randomization under its sharp null. Independence and zero mean alone do not imply this invariance.

The inclusive, fully enumerated, two-sided value is
$$
p_2(x)=2^{-G}\#\{s\in\{-1,1\}^G:|\textstyle\sum_g s_g x_g|\ge |T|\}.
$$
Under invariance the observed statistic is uniformly drawn from its sign orbit, counting multiplicities. On that finite orbit the upper-tail rank of an absolute value counts the entire tied block. At any cutoff $u$, at most $u$ times the orbit size has rank fraction at most $u$. Thus $\Pr_0(p_2\le u)\le u$. The same proof applies to the upper-tail value $p_+$ using signed sums. For each null arm marginal sign invariance suffices for Holm, and the arms can be dependent.

### Extremal sign count and exact threshold

Let $H=\#\{g:x_g\ne0\}$. If $H=0$, $p_2=p_+=1$. Otherwise zero coordinates repeat every sign assignment $2^{G-H}$ times. The maximum absolute sum is $A=\sum_g|x_g|>0$ and only the all-aligned orientation and its global reverse reach it on the $H$ active coordinates. If $|T|<A$, the observed orientation and its reverse are two additional distinct assignments. Consequently
$$
p_2\ge 2^{1-H},\qquad
p_2=2^{1-H}\iff\text{all active differences have one sign}.
$$
For $G\ge2$ the global minimum $2^{1-G}$ requires $H=G$ and identical strict signs. The one-sided minimum $2^{-H}$ requires all active signs to be positive.

Order the $K=K_{\rm arm}$ raw values increasingly. With inclusive rejection at $\alpha$, Holm's adjusted value at rank $r$ is
$$
\widetilde p_{(r)}
=\min\{1,\max_{i\le r}(K-i+1)p_{(i)}\}.
$$
If any true null is rejected, the first true null among the ordered arms must have passed a threshold at most $\alpha/K_0$, where $K_0$ is the number of true nulls. A union bound over those $K_0$ valid marginal values gives strong familywise control. Opening the procedure requires $p_{(1)}\le\alpha/K$. No two-sided rejection can occur with fewer than $G_{\min}^{(2)}$ acquisitions, where
$$
G_{\min}^{(2)}=1+\lceil\log_2(K/\alpha)\rceil .
$$
Indeed, compare $2^{1-G}$ to $\alpha/K$ and take a strictly aligned vector to attain the floor. At least one arm must have $H\ge G_{\min}^{(2)}$. With $z$ unavoidable zeros in every arm this requires $G\ge z+G_{\min}^{(2)}$. The analogous one-sided count is $G_{\min}^{(+)}=\lceil\log_2(K/\alpha)\rceil$. With a strict rejection rule, replace the comparison by $<$, adding one acquisition if $\log_2(K/\alpha)$ is an integer. These are resolution limits. Power also depends on the alternative and the distribution of cluster magnitudes.

### One dissenting acquisition

Write $a_g=|x_g|$ for active magnitudes, orient the observed sum so its dominant sign is positive, and let $b$ be the total magnitude opposed to that sign. For $b<A/2$ the exact subset formula is
$$
p_2=2^{1-H}\#\{B\subseteq\{1,\ldots,H\}:\textstyle\sum_{g\in B}a_g\le b\}.
$$
For a sign assignment with negative set $B$, its sum is $A-2\sum_{g\in B}a_g$. Thus membership in the absolute tail is equivalent to a subset sum at most $b$ or at least $A-b$. Complementation bijects these disjoint tails. At $b=A/2$ the observed statistic is zero and $p_2=1$.

At $G=9,K=6,\alpha=0.05$, $G_{\min}^{(2)}=8$ and the first raw cutoff is $1/120$. The sixfold factor in the table assumes the displayed arm leads the family, or the other five raw values equal one.

| Acquisitions, oriented toward gain | Two-sided raw $p_2$ | First Holm adjusted | Pass first step? |
| --- | ---: | ---: | --- |
| Nine strictly positive | $2/512$ | $0.0234375$ | Yes |
| Eight positive, one exact zero | $4/512$ | $0.046875$ | Yes |
| Seven positive, two exact zeros | $8/512$ | $0.09375$ | No |
| Eight positive, unique smallest magnitude negative | $4/512$ | $0.046875$ | Yes |
| $(6,7,8,9,-10,11,12,13,14)$ | $12/512$ | $0.140625$ | No |
| Eight $+1$, one $-1$ | $20/512$ | $0.234375$ | No |

With a unique smallest opposite magnitude only the empty subset and that singleton fit. With a distinct median magnitude opposed, the empty set and at least five singletons fit. In the displayed example no pair fits. With equal magnitudes all nine singletons fit. The same $20/512$ follows for any one opposite sign in a **sign-count** test that discards magnitudes. For the sum test a strictly median-sized dissent suffices to block the first step, but $20/512$ is not its universal lower bound. At later ranks the sixfold multiplier does not apply. For example, five arms at $2/512$ followed by an arm at $20/512$ yield $\widetilde p_{(6)}=20/512<0.05$.

For equal nonzero magnitudes and independent positive-sign probability $q$ under a specified alternative, only unanimous signs open the two-sided first gate with nine acquisitions. Its exact probability for a single candidate arm facing that gate is $q^9+(1-q)^9$, of which $q^9$ is in the intended direction. The table gives other sign configurations with the same $G$ and different cutoffs. There is no distribution-free acquisition count for a target power.

### Weighting and acquisition planning

Let $\mu_g=\mathbb E_1 D_g$ and $v_g=\sigma_g^2=\operatorname{Var}_1(D_g)>0$ under the planning alternative. For fixed weights and independent acquisitions, the squared mean-to-noise ratio of the sum satisfies
$$
\frac{(\sum_g w_g\mu_g)^2}{\sum_g w_g^2v_g}
\le\sum_g\frac{\mu_g^2}{v_g}.
$$
Apply Cauchy–Schwarz to $(w_g\sqrt{v_g})_g$ and $(\mu_g/\sqrt{v_g})_g$. If the mean vector is nonzero, equality holds precisely for $w_g=c\mu_g/v_g$, with $c>0$ for the positive direction. Equivalently, these weights minimize variance at fixed positive expected weighted signal when signed contrasts are allowed. If weights must be nonnegative and some $\mu_g>0$, replace $\mu_g$ by $\max(\mu_g,0)$ to maximize the *positive* standardized mean, by discarding negative terms in the numerator and applying the same bound. Weights use design values or estimates from independent training. Choosing weights from realized signed test gains invalidates the fixed-weight sign orbit in general.

For $a$ active acquisitions with common $(\mu,v)$, $\mu>0$, and $s$ independent saturated acquisitions with $(0,v_0)$, unweighted addition changes the standardized mean from $a\mu/\sqrt{av}$ to $a\mu/\sqrt{av+s v_0}$. Dilution is strict for $s v_0>0$. Deterministic zero differences have $v_0=0$ and change neither the sign-flip value nor this standardized mean, although they consume acquisition slots. Giving an acquisition zero weight removes an informative sign if its difference could be nonzero. SNR weighting can improve signal-to-noise while worsening discrete resolution. The variance comparison alone makes no claim of uniform improvement in exact randomization power or in an estimated Student statistic.

For prospective planning, suppose an independent stratum block with fixed weights has mean sum $M>0$ and variance $V>0$. With $R$ independent replicas of that block the standardized mean is $\sqrt{R}M/\sqrt V$. For a known-variance Gaussian sum with the same variance under the null, achieving positive-direction rejection probability $1-\beta$ at the two-sided first Bonferroni cutoff requires
$$
R\ \ge\ \left\lceil\frac{V}{M^2}
  \big(z_{1-\alpha/(2K)}+z_{1-\beta}\big)^2\right\rceil
$$
for the usual planning range $0<\beta<1/2$, where $z_u=\Phi^{-1}(u)$. This follows by solving $\Phi(\sqrt{R}M/\sqrt V-z_{1-\alpha/(2K)})\ge 1-\beta$. For non-Gaussian clusters this is a planning approximation. Exact sign-flip power requires a specified joint alternative and its probability of entering the rejection region, as in the sign example above. SNR weighting also changes the target when effects vary. Retain the equal-acquisition estimate for its original target, label a prespecified active-SNR contrast separately, and account for any additional confirmatory contrasts in the multiplicity plan.

### Reading the frozen Stage 9B result

The frozen scorer computes both tails, then supplies the **one-sided** $p_+$ to two six-arm Holm families. A pass requires adjusted $p<0.05$ and positive lower bounds from both Student and bootstrap procedures on both arm-minus-fixed and matched-minus-swap contrasts. For $K=6$ the one-sided best-case count is seven active acquisitions. The two-sided count of eight is relevant to a prospective two-sided protocol. The code enumerates all $512$ signs at $G=9$ and includes numerical ties with tolerance $10^{-15}$ on the mean. The source is frozen at revision `cd12c01` in `research/stage9b_sdr_soft_routing/`, in `blind_score.py` lines 255–325 and `soft_features.py` lines 333–373.

All six frozen arm-minus-fixed vectors have exact zeros on both `f708_snr20_QPSK` and `f433_snr20_QPSK`. The `4bit_model_a` arm has a third tie. With those zero patterns a **two-sided** first rejection is impossible even with perfectly aligned remaining signs ($6/64=0.09375$ for seven active signs). The actual one-sided first gate could open with seven strict gains ($6/128=0.046875$), but the smallest observed upper-tail raw value was $0.34375$, for `2bit_model_a`. All six adjusted values equal one. These observed differences and the additional decision gates explain why the hypothetical two-sided floor alone cannot establish the cause of the reported verdict. See `arm1_natural.cttc_captures` and `arm1_natural.cttc_summary` in `routing_results.json` at the same revision.

The group-invariance argument and the multiple-testing rule have distinct assumptions. The orbit distribution is needed to validate each raw test and Holm uses only valid marginal null values. [Hemerik and Goeman, *Exact testing with random permutations*](https://doi.org/10.1007/s11749-017-0571-1) · [Holm, *A simple sequentially rejective multiple test procedure*](https://www.jstor.org/stable/4615733)

## What actually happened on the held-out queries

Read the matched action streams and the frozen truth at revision **cd12c01e264f63b5561a31d8d7711001310aef70**. For each CTTC query compare the emitted action with its train-fixed action and look up both binary potential outcomes. If a switch corrects an error, count $N_+$. A switch introducing an error increments $N_-$. The remaining switches contribute zero. For acquisition $g$ with $n_g$ queries its exact gain is $(N_{g+}-N_{g-})/n_g$. The benchmark averages those nine fractions equally. The switch and outcome counts in the middle columns below are pooled for auditability.

| Matched policy | Switched | Corrected | Introduced error | Gains / ties / losses across acquisitions | Mean gain per acquisition |
|---|---:|---:|---:|---|---:|
| 1-bit A | 4,598 | 336 | 352 | 3 / 2 / 4 | −0.00080038 |
| 2-bit A | 5,393 | 399 | 382 | 4 / 2 / 3 | +0.00092985 |
| 4-bit A | 4,808 | 326 | 357 | 1 / 3 / 5 | −0.00175377 |
| 1-bit B | 3,914 | 257 | 291 | 1 / 2 / 6 | −0.00196563 |
| 2-bit B | 3,979 | 252 | 295 | 1 / 2 / 6 | −0.00231874 |
| 4-bit B | 4,506 | 291 | 326 | 1 / 2 / 6 | −0.00187147 |

There were 17,936 query decisions per policy. For example, on `f2450_snr0_QPSK` the fixed rule got $1407/1888$ correct. Exactly $182/1888=0.0963983$ decisions could be rescued by the other action. Among 472 actual 1-bit A switches, 44 helped, 53 hurt, and 375 tied. Thus the realized gain was $-9/1888$, leaving 138 oracle opportunities unclaimed. The oracle needed the realized outcomes to pick its 182 switches. Under compulsory switching of *every* query in the capture, the four query-specific (helped, hurt) counts would have been $(44,60),(46,53),(46,56),(46,46)$, illustrating heterogeneity even within a capture. Across the full panel the oracle advantage ranged from zero to $384/1888=0.203390$ on `f708_snr0_QPSK`. Equal-capture fixed and oracle accuracies were 0.877272 and 0.925294. The OFDM full control's 1-bit A rose from 0.916667 to 0.925000.

The empirical identity is model-free. Stage 9B's ridge predictors include the training mean advantage as an intercept. Model A fitted centroids by squared-error minimization. Model B searched binary direction tables and decoded by signs of train-fitted centroids. Neither training method enforces equal cell mass. Thus the counts establish the realized decision loss, while the Gaussian plateau, correlation and miscalibration explain *ways* such behavior can arise. The records do not identify a unique cause or the population gain of a newly trained asymmetric policy.

To reproduce the six counts in a clone containing that revision, this read-only query uses the standard library. It needs neither RF data nor training.

~~~python
import json
import subprocess
from collections import defaultdict

prefix = "cd12c01e264f63b5561a31d8d7711001310aef70:research/stage9b_sdr_soft_routing/"
def blob(name):
    return subprocess.check_output(["git", "show", prefix + name])

truth = json.loads(blob("routing_truth.json"))
rows = {r["id"]: r for r in truth["rows"]
        if r["corpus"] == "cttc" and r["arm"] == "arm1_natural"}
for stream in truth["streams"]:
    if (stream["arm"] != "arm1_natural" or stream["condition"] != "matched"
            or stream["policy"] == "0bit_fixed"):
        continue
    groups = defaultdict(lambda: [0, 0, 0, 0])
    for line in blob(stream["actions_file"]).splitlines():
        record = json.loads(line)
        r = rows.get(record["id"])
        if r is None:
            continue
        j = truth["questions"].index(record["query"])
        action, fixed = record["action"], r["train_fixed_action"][j]
        d = r["correct"][j][action] - r["correct"][j][fixed]
        counts = groups[r["capture_group"]]
        for i, value in enumerate((1, action != fixed, d > 0, d < 0)):
            counts[i] += value
    gains = [(p - m) / n for n, _, p, m in groups.values()]
    print(stream["policy"], list(map(sum, zip(*groups.values()))), sum(gains) / len(gains))
~~~

## Numerical models and interpretation

The standalone [verifier](verify.py) and [saved results](results.json) use a different evidence source from the archival count above. Their mechanisms and utility scales are specified, so the encoder's conditional expectation can be calculated. For each four-window simulation, use the same channel draw to compare every policy, independent fitting and evaluation blocks, and prespecified utility scale points $B=.7452,.877$. Reusing draws across scale points reduces simulation noise and does not generate extra acquisitions.

**Four Gaussian scores.** Let $H$ be centered normal with covariance eigenvalue 1 on contrasts and 7 on the common direction, so each pair of components has correlation .6. Observe $Z=H+N$ with independent $N\sim N(0,9999 I)$. With offsets $d=(0,.025,.031,.038)$, take $U_j=B+k(H_j-d_j)$. The posterior mean of $H$ is $C(C+\nu I)^{-1}Z$, by Gaussian regression. Write $H_j=\xi_j+\xi_c$, with independent unit normal $\xi_j$ and common $\xi_c$ of variance 1.5. Then $E\max_j(H_j-d_j)=E\max_j(\xi_j-d_j)$ and the latter maximum has cdf $\prod_j\Phi(x+d_j)$. Quadrature sets $k$ to give oracle gains .0964 and .013. This model illustrates additive utility at those accuracy scales. Its sample utilities can lie outside $[0,1]$.

**Four bounded circular-fading utilities.** Let $H\sim\mathcal{CN}(0,C)$ have unit diagonal and off-diagonal $\rho_h=.6$. Observe $Z=H+N$ with independent $N\sim\mathcal{CN}(0,70 I)$. Set $d=(0,.009,.011,.013)$, $k=.408,.055$ respectively, and

$$
U_j=B+k\left(\tfrac12-\exp(-|H_j|^2)-d_j\right).
$$

This lies in $[0,1]$ at both scale points. Each $|H_j|^2$ is unit exponential so $E U_j=B-kd_j$. Given $Z$, the posterior of $H$ is circular normal with mean $m=C(C+\nu I)^{-1}Z$ and covariance $V=C-C(C+\nu I)^{-1}C$. These identities follow by completing the square in the complex Gaussian density. A second completion of the square gives

$$
E[\exp(-|H_j|^2)\mid Z]=(1+V_{jj})^{-1}
            \exp(-|m_j|^2/(1+V_{jj})).
$$

A common phase rotation leaves every score invariant. The joint Laplace moment $E e^{-|H_i|^2-|H_j|^2}=1/(4-|\rho_h|^2)$ follows by integrating the bivariate complex Gaussian, or diagonalizing its $2\times2$ covariance. Each marginal has $E e^{-2|H_j|^2}=1/3$, yielding the pairwise **utility** correlation is $3|\rho_h|^2/(4-|\rho_h|^2)\simeq .2967$. Here the oracle selects the best realized channel-dependent success probability. The frozen SDR oracle selected the best realized binary payoff. The scale choice reproduces two examples of headroom without fitting the hidden channel law or the RF SNR. The illustrative high scale point can be compared with the measured mean oracle of .925294.

**Messages and scoring.** Both models encode old evidence only. The one-bit symmetric code compares centered innovations for windows 1 and 2. The two-bit code names the largest innovation among four. The four-bit code also quantizes the winner's gap above the runner-up into development-set quartiles. These symmetric codes respect the tested label permutations (within the first pair for one bit). The prior-blind decoder selects that winner, so its two- and four-bit policies coincide by construction. Another decoder learns the highest average posterior utility in each occupied bin from development data, keeping the same encoder. The asymmetric one-bit policy chooses a pair by the development envelope and sends the index of the posterior winner within that pair. This uses the known surrogate regression. Prospective SDR training would have to estimate it. Two bits can name the global posterior winner among four direct actions.

The two evaluation scores are paired differences in posterior utilities and in latent utilities respectively. They have the same population mean by the tower property. Posterior scoring integrates out fresh uncertainty and is more precise in this model. On the low-scale circular example the posterior one-bit asymmetric gain estimate is $2.1361\cdot10^{-5}$ with Monte Carlo standard error $4.18\cdot10^{-7}$. The paired latent estimate is $2.58\cdot10^{-6}$ with standard error $3.77\cdot10^{-5}$. Strict positivity for the chosen pair also follows analytically. The posterior mean vector has full support, and the attainable difference of two nonlinear posterior scores approaches $1/(1+V_{jj})$, greater than the second window's offset .009. An open set gives strict improvement and the reference action remains available everywhere. The latent oracle gives far more headroom than this pair's old-evidence gain.

For the low-scale setting, independent integration gives the circular pair population gain $0.0000217861$ and switch probability $0.0198636$. The verifier conditions on the first complex posterior mean. Given that value, the second is complex normal, so its squared magnitude has a scaled noncentral chi-square law with two degrees of freedom. Integrating above the score crossing gives the switch probability. Weighting that density by an exponential of negative squared magnitude gives another rescaled complex normal by completion of the square, which supplies the truncated expected gain. For the four-action Gaussian pair the corresponding gain is $0.0000209717$ and switch probability $0.0385499$, using the normal positive-part formula.

**A shared bit for four late binary queries.** An independent uniform $J$ selects one of four binary decisions. The old evidence is $(A,s_1,\ldots,s_4)$ with independent fair signs and $A=1,9$ of respective probabilities $15/16,1/16$, independent of the signs. The fixed action gives utility .8. On query $j$ the incremental utility of switching is $.01(As_j-2+5\xi_j)$, with fresh independent fair signs $\xi_j$. Both utilities lie in $[0,1]$. Thus the posterior advantage is $.01(As_j-2)$, and the prior favors the reference on every query. The verifier evaluates all 32 early states and every subset of $2,4,16$ rows from the 16 binary decoder rows. Under zero prior penalty it first finds a globally optimal book closed under complement, with equivariant tie-breaking. It then holds that encoder fixed under the true prior, evaluates both the original and optimal cell decoder, and optimizes the book and encoder jointly under the true prior.

| Shared bits | Prior-blind policy | Refit decoder on same cells | Optimal true gain |
|---:|---:|---:|---:|
| 1 | −0.0071875 | 0 | $17/25600$ |
| 2 | −0.0053125 | 0 | $61/51200$ |
| 4 | −0.0025000 | 0 | $7/3200$ |

All entries are gains relative to .8 and come from integer enumeration. For the best one-bit pair, the all-switch row wins when $A=9$ and at least three signs are positive. Its probability is $5/256$. This leaves a positive gain even though re-decoding the balanced-prior cells achieves zero. Four bits attain the unrestricted posterior value, while the realized-utility oracle gains $13/800$. This example preserves the delayed query and bit accounting of Arm 1.

**Power example.** Each synthetic stratum has a fixed absolute gain (in arbitrary common units) and an independent sign with positive probabilities $(.9,.75,.5)$. Magnitudes are $(1,1,4)$. Their mean/variance ratios are proportional to $(10,3,0)$. Strata repeat in equal proportions, and each of five companion arms has zero differences, so rejection of the leading arm at the first gate equals a Holm rejection. The verifier enumerates the null signed sums with multiplicities and sums the *alternative* probability of every rejecting total. At $G=9$, zero weighting the third stratum leaves six signs and makes two-sided rejection impossible. At $G=12$ the weighted contrast has eight active signs and its exact power is 0.207595 versus 0.036042 for equal weighting. This is a fully specified alternative, with a distinct estimand and no fitted CTTC power claim.
