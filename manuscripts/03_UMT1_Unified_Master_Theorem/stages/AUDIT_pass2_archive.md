# UMT-1 / Pass 2 — independent archive review

**Verdict.** I found no blocking gap in the stated AR1, AR1f, AR1K, AR1C, AR2, AR3 or AR10S under their actual quantifiers. I audited all 2,628 lines of `stages/M2b_archive.md`, SHA-256 `6B8241D5D768B6B5C82E5E54914D2F3BA532E06433CA3B2EA8B103E5C7891C6B`, including AR5e+ and AR8a+. I reconstructed the argument before reading `AUDIT_pass1_ARcore.md` and `AUDIT_pass1_ARedges.md`. Neither an external source nor an unfinished upstream result is used. The author chapter was not edited.

There are three additional results below, not premises of the verdict.

* A weighted finite cutoff gives summed thinning cost **$3J$**, with the same posterior cap and rate interval as AR8a+.
* A sharper marker estimate gives **$-40$ in place of $-64$** on the lower side of AR2.
* A different chain weight and a modal path bound give **$\mathscr L\ge\ln n-40$ for arbitrary laws**, with no decoder hypothesis. This matches AR1C up to an additive constant; in particular its half-log entropy loss is necessary, not just achieved by that construction. This does not settle the leading constant for unrestricted adaptive readers. The old successor weight is invalid for nonuniform fibers; the new one is essential.

## 1. Scope and possible misreadings

1. All four KL costs use the **same background**, with centers and reader rules frozen. A private independent encoder tape may be exposed on a converse while retaining the tested decoder and improving either endpoint optimum. The uniform fiber argument is after that exposure. AR3's upper comparison is instead with the deployed, possibly stochastic, archive. Public tape averaging precedes the maximum defining $g_n$.
2. The order in AR1 is fixed $\varepsilon,\tau,k$ before the length limit. In fact at fixed $\varepsilon>0,k$ the liminf in AR1 is a **limit and an infimum over all lengths**. Let $f_m$ be the feasible infimum of $D_k$ at length $m$. By AR4b, every $b'\ge b_0(\varepsilon)$ has a feasible archive. For any feasible $m$, use independent copies of its nearly optimal archive and one extra block of length $b'\in[b_0,b_0+m-1]$ chosen to make the total length $n$. The label sizes multiply; the same side is erased in every block, and the reader operates only in the requested block. Both endpoint inequalities survive averaging, and the final block contributes at most $(b_0+m)/n$ to the error. Thus $\limsup f_n\le f_m$ for every feasible $m$. The reverse bound on $\liminf$ is immediate. Moreover, repeating two archives to a common length, then mixing by public tape, proves convexity of $b+L_k(\varepsilon)$ on $\varepsilon>0$. Neither claim is one of finite attainment at a boundary.
3. In AR1K, refine $W$ by a pre-request report $C$ but keep the old centers. The four costs increase in total by **exactly** $2I(U,V;C\mid W)$: pair each marginal information term with the opposite conditional one. This gives the same obstruction with $\mathscr L/(2n)$ replaced by $\mathscr L/(2n)+I(U,V;C\mid W)/n$. It is not a license for a free report generated after seeing the requested index. A query-specific answer bit carries the target while revealing at most one bit. AR10S likewise needs the adapted stopping-time hypothesis; a stopping signal containing uncharged target information breaks the statement.
4. Suggested editorial clarifications only: AR1C's exchangeability is under **swapping words**, not arbitrary simultaneous permutations of positions for a fixed nearest-center table. In AR5.11 write $o_{\alpha,z}(m)$ if the two fixed averaging windows are to be explicit. In AR7 the generic first and second replacement rules always require bounded multiplicity and selection from the stated conditioning variables; they are not assertions about events selected after looking at both endpoints. The reviewed chapter does impose these conditions.

## 2. The long converse: independent checks

### AR5a–c: what calibration does and does not buy

The deficient assumption to avoid is that one-site posterior calibration gives joint posterior independence. The proof does not make this substitution. In the row norm the base space already includes every **common** $o(m)$-entropy record. For a candidate projection, take nested finite joins approaching the norm supremum. A diagonal choosing join $j$ only where its norm error and entropy ratio are both below $1/j$ (with a harmless relaxation of the supremum tolerance) realizes the supremum. The norm increment from adjoining any further small record is the squared difference of nested conditional means, hence zero. For records small only after revealing $Z$, the rank code works even if $m\to0$: the nonempty-batch probability $s_0\le m$ gives indicator entropy at most $s_0 h(r/s_0)\le m h(r/m)$, and the remaining entropy is bounded by $2E\ln N+O(r)$.

The lower bound for the sparse-coin entropy in AR5.4 removes the **current selection indicator before** adding all pins to the conditioning. Doing this in reverse would not prove the formula. A diagonal violating the iterated limit at fixed coin bias would give a common mask/coin record of entropy ratio at most $h(\alpha)+\alpha\ln2\to0$, contradicting the maximizing projection. Thus public independent masks do not improve old projections. Conditional information $o(m)$ suffices for projection independence, including with a record on either side; it is not claimed that it makes the whole words close in TV.

For AR5.5, after subtracting $I(J_j;X_j\mid N,X_{<j})$ the one-site log likelihood contributes the prior KL of $y_j$ **minus** the actual posterior KL to the ideal affine posterior. The dropped sign is correct. The symmetric limiting contraction is $R=c^2\theta(1-\theta)/[a(1-a)]<.591$. With only one-site calibration, the small-refresh contraction AR5.8 is justified for the original visible $f$, not for an arbitrary hidden-record augmentation. The stronger joint-product comparison is what permits the latter in AR5.7. The sparse-center derivative in AR5b charges conditional channel error only at unsampled sites, accounting for the denominator $1-x-y$. The proposed integration segment stays at distance at least $\delta/2$ from the singular edge.

For paired groups conditioned on the intermediate word, the omitted old sources and still-unseen destinations belong to disjoint pairs. Their conditional information is bounded by the joint comparison KL. This proves the composition of projections after each swap, and also that dropping any required group kills the corresponding label. Low-order orthogonality needs only comparisons on pairwise unions. The high-order **sum** is first projected onto $X$, where the entire $(X,Z)$ product comparison is valid. The color limit comes after the problem limit at fixed color count. The generating-function argument uses $t<1$, so no continuity assumption at one enters the estimate.

### AR5d–f: pinning, rare rows, and recovery

At fixed refresh, average over the pin intensity $[\alpha,2\alpha]$ before taking $\alpha\downarrow0$; the mask interval $[z,2z]$ shrinks later. A fresh row coin has conditional mean $1/4+g_i/2$, hence the projection increment on $g_l$ is $\operatorname{Cov}(g_i,g_l)^2/[4\operatorname{Var}(\text{coin})]$, at least the covariance square. The same calculation with a competing record and Pinsker bounds its average residual squared gain by $2H(A'\mid\mathcal B)/(\alpha m)$. Here $A'$ must be chosen before the new coins. AR5.10 uses differences of the endpoint values at $z,2z$, **not** differentiation of an ultralimit. Counts can be truncated separately at each finite instance: its row counts, word lengths, and all covariance entries are bounded before taking the cutoff. No uniform second moment assumption on $m_D$ is needed.

For the mask-KL polynomial $J$, convexity gives $[J'(2z)-J'(z)]/z\le J(1)/[z(1-2z)]$. Its second derivative is the ordered conditional pair-information sum. The extreme-column penalty is needed even with this estimate. If $p_j<\xi/4$, a fresh coin sends it to at most $3p_j$ and the expected penalty increase is at least $\operatorname{Cov}(g_i,Z_j)^2/(6p_j)$. Thus it controls the standardized coefficient. For the spectral cuts put $a_\alpha=\lim E\|\Sigma_g\|_F^2/m$ at fixed $z$. Taking $N=\sqrt{(1+a_\alpha)/\alpha}$ gives $\alpha N\to0$ and $a_\alpha/N\to0$ by AR5.11. The two-matrix cross term divided by $m$ is $O_z(\sqrt{\alpha a_\alpha})=o(1)$. Only then should the bad and extreme thresholds decrease. In AR5.13 the positive-part functional is convex on the remaining bits for **each realized conditioning state**. Its downward squared differences sum to at most $C m_D\|L\|_{\rm op}^2$. The resulting tilted expectation error is at most $C\sup\|L\|_{\rm op}\sqrt{m\,E D_{\rm rem}}=o(m)$. This justifies using a selector depending on $D_t$, rather than pretending that the covariances are independent coordinates under the true law.

I rechecked AR5e+ without using the monomial-to-Bernstein substitution of the prior proof. The verifier solves the rational Bernstein collocation systems at equidistant nodes, with interval right sides; all **14 coefficients** exceed $1/5000$ both with zero slope and with $\lambda_*=1/200000$. A tensor basis of degrees $(1,2)$ gives six positive coefficients above $1/5000$ for the combined split expression, independently of the concavity shortcut. Interpolation is rigorous because the degrees are known exactly, not because a mesh happens to be positive. The second split uses a shared seed: at prescribed restrictions the projected residual variance is $s\operatorname{Var}(F_1-F_0)$ and an integer-valued difference has second moment at least its mean. No independence of the chosen coordinate after selection in the actual experiment is assumed.

At equality the common conditional means of $f,T,Tf$ are respectively $a,\theta,M\theta$. The projection defining $g$ can be realized by pins of visible $f$ given $Z$; a hidden maximizing record would not yield a visible list. First-level saturation gives a largest positive coefficient tending to one, and the true covariance tends to $s$ by the Frobenius estimate. For the reuse tail there is an even shorter contradiction: after disclosing the values on columns of diverging multiplicity, the conditional mean of $f$ is still near $a$ by the fixed-rate extension and subsequent rate limit. It cannot simultaneously fit a known binary value on a positive fraction of rows since $a\in(0,1)$. At a fixed cap, the selected sites have bounded multiplicity, so the comparisons with $X_l$ and $J_l$ are legitimate. The cap is removed before the final refresh limit.

The disjoint-mask argument must not disclose the refresh tape when it charges the mutual information of the two lists. Common pins cost $o(m)$ in the successive limits. One bit per possible row/name in the **public random table**, followed by posterior resampling conditioned on the transmitted color string, avoids an unsupported $o(m)\log(\text{number of names})$ estimate. Each list is marginally independent of the color table; conditional on the two lists in the independent reference the string equality probability is $2^{-d_H}$. The KL chain thus pays $(\ln2)E d_H$ out of the string entropy. Only after this argument is it valid to fix the tapes by averaging.

### AR6–7: the actual scale of a selected batch

For the long-center telescope, conditional on $U$ the noisy $T$ is independent of $(I,V)$. This gives $\sum I(I;V_j\mid F_j,U)=H(I\mid U)$ even though $T$ was randomized. On tiny-$S$ states the two channels cannot be controlled merely by counting all columns. The comparison constant follows from $2/(.05\cdot.95)<48$. The large posterior branch gives $Sd/64\le E_j+49S$, and $d>8191>128\cdot49$ suffices to make $P_j\le2Sd\le256E_j$. The complement carries $O(m)$ total mass with a fixed, possibly huge constant. On the short side the second AR6.3 term really needs the complete flip cost: the verifier enumerates the displayed two-bit counterexample, for which $I$ determines $V$ but the term exceeds $.04$ in both orders. The suffix argument for the state entropy is valid since the **final** state is determined by $(D,U)$ and independent of which order was used in the analysis.

AR6b needs separate fair-product laws of the active $U$ and $I$, not their mutual independence. The conversion constant satisfies $a-e_*=2cU_0/M$. AR6c upgrades the additive small-information defect to an exact statewise contraction only after maximizing the report functional; refining just one positive-mass state proves the local bound. Conditional mark information in AR6a uses the larger $D_1$, but the short-word marginal comparison uses the smaller $D_0$. Only the $|S|$ paired long rates are changed. Changing every rate could cost $n\varepsilon$, much too much for a batch of vanishing expected size. On resampling the list given the hidden data, conditioning on both records costs at most twice their entropy. Inverting the two-channel tensor on unequal columns is uniformly legitimate since both determinants tend to $c>0$.

The inverse of the hidden permutation $\pi(W,U)$ is legal **in reverse**, giving the $4n(S-S_0)\ge2\mathcal K'/\Delta$ charge in AR7.3. The conditional product estimates on a selected expected batch $O(D_*)$ cost $O(\sqrt{D_*o(D_*)})$; no global $n$ factor is available. AR7.5 is not needed on the entire bank: reciprocal small edges cancel, and the boundary has size $O_{t_1}(D_*)$. In the negative-change event the score is $1-2U_i$, giving $-(2p_1-1)x+2z$ by calibration. The positive-change contribution is $-cy+2c\sum\Pr(R_i,f_i=1)$ by the one-endpoint comparison. On the nonreciprocal boundary one must first **drop** the negative-change restriction before AR7.5, as printed. The resulting $G_i$ is available from hidden data and independent coins conditional on the own report. Choose $t_1$ first, then $\xi$, then $t_2$. The weights $.57,1.43$ sum to two and leave all three strict margins. The limiting measure is weighted by mismatch mass, not by the number of rows. The last conditional redraw preserves the forward $F$ mass, which suffices.

### AR8 and AR1K

The AR8b posterior loss is $O(\mathcal K/s_0)$, not $O(\mathcal K/s_0^2)$: both reverse mismatch probabilities are $O(s_0)$, so passing from square roots back to probabilities saves a factor $s_0$. In the two-ended path estimate disagreement of either score forces a mismatch on the visited path or designated column from either end. Charging nonzero scores only is what permits $p\downarrow0$.

For AR8c the sampled success potential and rates are functions of the smaller background $(W,S,U_S)$ and current word. Distinct-site membership, not visit count, is stable across a flip of that site. The forward flows in the two disintegrations then coincide after projection. The derivative of the moving reference is $\partial_t\ln Q^t(x)=\sum_j c_j(x)$, while $\sum(B-A)=E\sum_j w_jc_j$. Thus the sign of the conditional correction in AR8.3 is negative. First visits in the independent replay are bounded centered increments, not all visits. The important dimensionless remainders are
$$
 \frac{t_*}{p\sqrt\mu}=\frac{k^{-1/16}}{p\sqrt T},\qquad
 \frac{\sqrt{\mu/r}}p=\frac{\sqrt{T k^{-1/16}}}p,\qquad
 k^{1/4}r/t_*=k^{-1/8}.
$$
The first two tend to zero, the last is $o(p)$. The sampling correction pays $I(S;X^t\mid W,U)$; the evolving word is not independent of its mask. The backward-flow difference factors as the common positive multiplier, times the difference of the two reference odds, times the posterior error of the center. The slope stays away from zero. High-load sites can be discarded by the expected load bound. Nothing requires $np$ or $nr$ to diverge.

For AR1K, failure of a uniform neighborhood and constant produces a sequence of rate pairs tending to $(a,b)$ with $k\mathscr L/n=o(\ln(ek))$. A bounded depth may be increased slowly even past $n$. **Use the moving rates for the flow**: an early change to $(a,b)$ could cost $nO((p_0-a)^2+(q_0-b)^2)$, not necessarily $o(n\ln k/k)$. Change rates only for the whole-batch $o(n)$ comparisons in AR6. The original error assumption is on both directions averaged, and preservation of their sum suffices. No AR7, AR8a, AR8b, uniformity of fibers or equality-case name recovery is needed for this part. For AR1f the basic barrier supplies $p\ln k\to\infty$ on a hypothetical violating sequence; for fixed positive $\eta$ the length subsequence with $p\ge\eta/2$ is selected before applying the two finite inequalities.

## 3. A finite AR8a+ refinement: summed cost 3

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
$[(1+11881/13920)/.63+.05]J<3J$. Its retention rate $m'/(4N)$ is in the required interval. For $J=0$ use independent thinning and for $J=\infty$ report all true members, as in the chapter. The result is a constant improvement, not a claim of optimality.

## 4. Other directions and endpoints

**AR4.** The local entropy surplus has negative quadratic coefficient $-a(1-a)/(2b(1-b))$ in $t$. This gives $t\asymp\sqrt{\varepsilon}$ and $e_*-E_1\asymp\sqrt\varepsilon$ with the required sign. The per-direction error identity AR4.2 remains valid for a survivor-dependent permutation since its one-count is unchanged. In AR4a the good pair identifies its label; it is the pair count, not a presumed law of the selected translation, that gives simultaneous upper bounds. Indeed the failure bound times $4^n$ even tends to zero, so an all-source covering table exists eventually at fixed surplus.

The two parities in AR4b cost less than two in distance after mixing. The conditional strip entropy has **plus** log retained mass; the two outputs together identify only one center. The rounding proof of the standalone assertion has polynomial loss at most $k^{18}$ up to constants versus entropy surplus $100\ln k$. It is important that the full-read inequality is strict at $\tau=0$. In AR4c the fourth moment removes only $O(1/k)$ under the tilt, below the strip mass $O(k^{-1/2})$ with matching lower bound. Conditional on the true row, its flags and both words, the reweighting does not bias rival rows. The truncated projection has density $\sum_{i:x_i\le12}e^{x_i}$; using the untruncated law in the log bound would forfeit the saving. The mixture raises copy error by $C_5q_*\ln(e/z)/(k\Delta)$, not half that quantity. Lowering the adjusted endpoint moments at fixed $\bar S$ preserves that copy error. For $L\ge H_0^{2/3}$ the ratio $L/\sqrt k$ diverges uniformly, as required by the tilt window.

**AR9c.** The outer center is selected by total distance, giving a uniform weight layer under the public-table law. The inner tables are independent of this selection. The fixed-sum extremum argument for the lower tail only equalizes **interior** probabilities; deterministic shifts are harmless. The two square-completion checks respectively require $L_c^2/(4nsA)<1$ and $L_i^2/(4\cdot.012nB)<2$. The integer upper estimate for all $n<128$ is below $29.47196$. My enclosure of the second moment at 128 is $(.2096925,.2096926)$; both log-affine numerators already exceed twice their slopes there. The final upper constants are $<9.246$ and $(30.39874,30.39875)$, so the printed upper $32$ is safe. This does not establish a limiting value of the remainder.

**AR10.** For an optimal fixed budget, on branches that would never read the selector one may report zero and save the last would-be evidence read. For the simultaneous comparison the substituted selector must instead preserve the original clock, allowing idle steps. The verifier independently optimizes the entire selector/evidence experiment by backward recursion on partial assignments. The transfer to a deterministic archive correctly freezes one posterior index per source value **after** replacement of the source marginal. Summing the variance estimate over all fixed-size local sets controls even index-dependent trees, while the joint TV cost of the preceding replacement is charged once. The full-read prescribed loss requires a separate bounded-function estimate. The record-deadline recursion has offset $+2$ because $j=s_i+1$ and the fixed comparator spends one additional probe. Averaging over special-target locations and randomization before choosing a failed deadline is essential. This proves a gap in mean error at some fixed deadline, not a guarantee conditional on an endogenously selected stopping event.

## 5. A sharper finite marker, and the uniform-fiber lower bound

The following also isolates exactly where uniformity becomes necessary in the printed argument. Work first with arbitrary joint laws, arbitrary deterministic centers, and the four costs at $(a,b)$. In fact the marker and the next section work **uniformly** for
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
  $
  .056[.18(1-a-.0002)-.003]-\theta b-.0001>.0002.
  $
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

When the two conditional fibers are uniform, the printed AR9b proof is now unchanged except for $7$ instead of $1$ in the bad-point contribution. Each directional deficit $E(\xi-\ell-\lambda)$ is at most $1+10\ln10+1+7+2<40$. Thus $\mathscr L/2\ge\ln n-40$ on these fibers. AR4.1 implies $n\Lambda g_n\ge\ln n-40$ in the original model. The reduced cutoff in this paragraph is $40$, not a claim that the numerical constant is optimal.

## 6. A matching arbitrary-law converse to AR1C

**Claim (RA2).** Under the AR1K conventions, for all $n\ge1$, all laws and deterministic centers, on the whole rectangle of §5, irrespective of any reader,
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

**Proof.** Coarsen a general background to the two center maps as in AR1K. The four costs cannot increase, so it suffices to work with finite backgrounds. The reductions and marker in §5 apply. Fix the direction $X=U,\ Y=I(W,V)$, suppress $W$ when convenient and use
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

**Full-depth implication for AR1K.** At the exact root rates and $k=n$, the infimum of $k\mathscr L/(2n)$ under $D_{\rm dec}\le e_*-\gamma$ is $\tfrac12\ln n+O(1)$ for $0<\gamma\le\delta_*$. Indeed AR1C's center reader already achieves error $\le b$, and RA2 is unconditional. For $\delta_*<\gamma\le e_*$ the order instead is $\Theta_\gamma(n)$. Write $z_i$ for the actual conditional flip probability about its specified center. The full-information Bayes error is the mean of $\min(z_i,1-z_i)$, hence at least $b-\operatorname{mean}|z_i-b|$ by the unit Lipschitz bound. Any such reader forces $\operatorname{mean}|z_i-b|\ge\gamma-\delta_*$. Projection onto single sites and Pinsker give $\mathscr L\ge4n(\gamma-\delta_*)^2$; deterministic zero words and zero centers give the linear upper bound. This conclusion is about arbitrary laws at full depth, not the leading constant of the $k=o(n)$ obstruction.

**Optional interpolation.** For a finite background $W$ with nonuniform conditional joint densities, let $s_1>\cdots>s_d>0$ be the distinct positive atom masses at a fixed $W$, and set $s_{d+1}=0$. From an atom of mass $s_i$ draw a label $L=j\ge i$ with probability $(s_j-s_{j+1})/s_i$. Given $L=j$ the law is uniform on the superlevel set of mass at least $s_j$. Let $Z=\sum_{j=1}^d(s_j-s_{j+1})/s_j$. Against the probability vector proportional to those summands, the conditional label likelihood ratio is at most $Z$. Thus
$$
 I(U,V;L\mid W)\le E\ln Z
 \le E\ln\big(1+\ln(s_1/s_d)\big),
$$
the second inequality following by integrating $1/x$ on the intervals between positive masses. Applying the uniform-fiber bound after this refinement, retaining the old center maps, and using the exact information charge in §1 gives
$$
 \mathscr L/2\ge \ln n-40-E\ln Z.
$$
This may improve RA2 on nearly uniform fibers. It is not needed for RA2 and cannot replace the nonuniform successor argument on arbitrary supports.

## 7. Replay and limits of the evidence

I ran `python -B -X utf8 repro/check_review_archive.py` under Python 3.12.7, optimization zero, assertions enabled. The script uses only the standard library and has no author imports, files, randomness or network inputs. Its SHA-256 is `7D751014245BD6286276E5CEBFB9A7EBE8DCDDD639353E48D222FBB2F3271AEB`.

* Exact bracketing of the entropy roots, the Bernstein tests, marker constants, modal and weighted-tail constants, all 127 small lengths and the upper estimates at 128 passed. The log enclosures use rational range reduction and a positive atanh tail; no floating-point tolerance decides a strict sign.
* On a correlated four-site pinning example with a rare bit, the reveal derivative and the single-mask variance identities hold exactly. The posterior tail-penalty checks and the two entropy second-derivative comparisons passed. I also tested a survivor-dependent inverse pairing and the two-order mixed-information counterexample.
* Two dependent subset laws, including a law with no initial inspection but later forced inspections, were propagated over all histories to 13 shared before-arrival cutoffs. The posterior caps, inspection charges, redraw bound and weighted cost all passed. In the coupled flow example, the single-flip and projected backward slope identities are rational equalities; entropy-derivative residuals enclosing zero are consistency tests only.
* For the RA2 extension, all 496 binomial size splits through length 32 passed the exact modal-path checks including ties. On a nonuniform six-site witness, the old **uniform-fiber** conditional transition estimate fails for all 504 ordered successor tests; the adjusted identity RA4 and exact reconstruction of the law from chain weights pass every test. The witness uses all points as hits to isolate the density identity, not to simulate good frequencies at six sites. A superlevel mixture reconstructs the law and obeys the separate label-information bound.
* The five-evidence-bit, six-observed-bit selector witness uses two parity groups with distinct reliability. Independent optimal decision-tree recursion on both laws verifies the selector formula at all positive budgets through six.

Output: `PASS check_review_archive: rational gates, pinning, thinning, flows, selector; nonuniform repair 504/504, old-weight failures 504`. The reported failures are intentional negative controls for an inapplicable extension, not failed assertions. The checks are not a machine proof of the universality, row-limit, or asymptotic claims. They imply no computational value for $c_\gamma$, no matching logarithm in the intermediate critical regime, no sharp adaptive leading constant, and no convergence of the all-length remainder.
