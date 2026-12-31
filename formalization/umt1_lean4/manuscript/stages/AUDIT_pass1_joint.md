# Pass 1: independent adversarial audit of GE, GX, BK8d and ED3b

## Decision and version boundary

**Accept the revised statements in scope.** I found an actual counterexample to a merely marginally uniform interpretation of the delayed index, and another to a finite pre-pilot coefficient table for arbitrary raw encoders. Those issues are repaired in the versions of GE2 and GX1 re-read for this pass. I also re-read the added GX4b, its uniform finite-length argument, and the numerical circle example. The manuscript's rate comparison is an **order** bound at finite depth; the closed calibration formulas are exact, but do not identify a sharp Gaussian-primary finite-depth constant.

Reviewed `stages/M2_general.md`, `stages/M3b_physical_joint.md`, BK8d in `stages/M1b_bellman.md`, and ED3b in `stages/M2a_edits.md`. Checked the relevant premises of M1–M4, DR3, BK8a–c, FW1–FW6 and FW8, AR1K and EQ1–EQ4. This pass checks how AR1K is invoked, **not** its long internal proof. No assumption on any critical-window conjecture, or on any external unfinished result, enters my checks. The replay is `repro/check_audit_joint.py`, independent of all author code.

### Findings and repair status

| Location | Adversarial finding | Disposition in the version checked |
|---|---|---|
| GE2 | A uniform marginal query need not sample the iid source without bias. | **Repaired**: the queried index is now explicitly independent of the word, label, tape and coins. |
| GE2 duality | Normalizing the rate coefficient by comparison with an optimum only works on the feasible branch. | **Repaired**: projection separation and positive scaling cover the empty feasible set; the empty menu is handled separately. |
| GE2 achievability | Compactness and strict mean slack alone do not imply stable deterministic codes. | The stated support-relative stability and fallback hypotheses suffice. An explicit removal counterexample is given below. |
| GX1 | The ideal measurable rule need not have finitely many pre-pilot coefficients. Also, no-frame loss is an expectation, not in general a realized-sample bound. | **Repaired**: finite coefficients are asserted only for the construction; the text now uses conditional expected loss and handles zero pilots. |
| GX3–GX4a | At low primary SNR the endpoints can be impossible; a finite order upper bound would then be false. | **Repaired**: sufficiently large primary SNR and $n,k_0$, the fixed gap and the range of frame loss are stated. The infimum rate is identified. |
| GX4b | The small-loss strict-convexity shortcut for stops cannot simply be extrapolated until the reliability multiplier vanishes. Small shell radii also require fresh concentration estimates. | **Checked**: convexity of the **derivative** and the uniform one-sided shell construction resolve both objections. |
| ED3b | The two starting contexts in the pooled-prior example must specify the sign in the resolved half. | **Repaired**: a fixed resolved sign is now specified. |

Minor notation: in GX3, $M$ in an entropy means the archive label, not the order in $C_M$, and $W=(M,R)$ is a record, not the $W$ denoting a fresh proper Gaussian in GX1. Using $L$ and $W_0=(L,R)$ in GX3, or stating the switch explicitly, would help. For GE1's two bank references, “fitted product marginal” must mean flips of the chosen zero-read center with the **same comparison crossover** as in AR1K, not the product of the true conditional marginals coordinate by coordinate. These are presentation suggestions, not new assumptions for the actual FW4/GX3 proof.

## GE1: exact ledger and scope of the cut

Write $Z=Z^n$. The independent tape gives
$$
H(S)-H(S\mid W)=H(M\mid R)-H(M\mid S,R),\quad
H(M\mid S,R)=H(M\mid S,Z,R)+H(Z\mid S)-H(Z\mid S,W).
$$
For any normalized primary reference of finite cross-entropy,
$\mathcal A-\mathcal K=H(S\mid W)$. Further,
$$
\sum_i I(Z_i;S,W)=\sum_i H(Z_i)-H(Z\mid S,W)-\operatorname{TC}(Z\mid S,W).
$$
Insert these identities and split each term on the left through $V_i$. The difference **right side minus left side** in GE1, if its Markov premise is dropped, is exactly $\sum_i I(Z_i;V_i\mid S,W)$. Thus the direction and every coefficient of GE1 are right; without the premise the desired lower cut can fail. An already revealed $Z_i$ must not be charged twice, and $\mathcal D$ is essential for a correlated source. Equal weights on the two generative bank orders give half the sum of two marginal and two conditional divergences by the chain rule; multiplying the two conditional laws would not give that ledger.

For GE1a the posterior centering term vanishes by iterated expectation, not by conditional independence of the targets given $W$. Each law-policy pair entering the infimum must jointly realize the vector or be a relaxation of it. Conditioning on an exceptional history and imposing an unconditional total-correlation bound there would not justify such a relaxation. The script tests exact exponentiated entropies with a nonconstant independent tape, stochastic encoder, correlated targets, unequal reference weights and coarsened records. It also makes $V_1=Z_1$ illegally and verifies the precise nonzero discrepancy.

## GE2: feasibility, actual posteriors and two stress tests

With an independent uniform index the expected information of its record is $n^{-1}\sum_i I(Z_i;M,R)$, at most $\ln|\mathcal M|/n$ by iid subadditivity. The barycenter is $\pi$. In the compact convex hull of posterior, cost and divergence, preserve mass, $m-1$ mean coordinates and $j$ cost coordinates. More than $m+j$ atoms permit a two-sided perturbation; the objective slope must vanish at an optimum, so an atom can be removed. The upward extension of a compact convex set by a closed orthant is closed (extract a convergent subsequence of the compact summands). A separating rate coefficient is strictly positive on the feasible branch by comparing with the optimum itself. On the infeasible branch the projection gap alone forces the dual to infinity. This does not assert dual attainment.

1. **Uniform but dependent query.** For iid fair bits choose uniformly among the positive positions, defaulting to a uniform position on an all-negative word. Exchangeability makes the index exactly uniform. Guessing positive with zero labels beyond a single constant label has error $2^{-n}$. For $D=1/4$ and $n\ge3$ this contradicts the positive independent-query bound $\ln 2-h(1/4)$, which follows from the entropy chord/concavity calculus. The revised independence condition excludes the attack.
2. **Compact but unstable menu.** At a fair binary source permit unit cost everywhere and cost zero only at posterior probabilities $a=\sqrt2/4$ and $1-a$ (close upward in the box). This is a compact menu with fallback. The equally weighted two special atoms give strict slack at $D=1/4$. Mixing them into a finite optimum by a vanishing weight gives strictly feasible approximants of the same limiting rate. Yet every supported cell of every deterministic finite encoder conditional on a public seed has rational posterior, and incurs cost one. Indeed $8k^2=l^2$ has no solution with $l>0$ by the parity of the exponent of two. Thus the deterministic claim would fail without stability; this argument does not rule out private randomized encoders. It is independent of the no-slack obstruction at a cost boundary.

For the positive result, fix one finite approximating mixture **before** taking $n$ large. The rounding within positive row entries has uniformly bounded total error, hence $n_a/n\to w_a>0$ and $n_{za}/n_a\to x_a(z)$ uniformly, with no new support. Every positive limiting entry has a common positive lower bound for this fixed mixture. At positive conditional entropy, $V=\exp(\Omega(n))$. All word degrees have mean in $[n^8,n^8+1]$. The first union bound is at most $2m^n e^{-n^4/3}$. After fixing a good incidence list, independent assignments across **words**, not across cells, suffice. Every positive count in a list entry has expectation $\Omega(V/n^8)$; there are at most $mn(n^8 m^n+1)$ counts up to the additional cell sizes. The second concentration exponent is $\Omega(V/n^{12})$, which dominates their log count. The coordinate ratios differ from their joint-type values by multiplicative factors between $((1-u)/(1+u))^2$ and its reciprocal at $u=n^{-2}$. Duplicate index sequences are harmless as different list entries. The type tag is essential to obtain the true posterior by uniform counting. When the conditional entropy vanishes, exact type-word transmission has the claimed exponent without this allocation argument.

There are at most $(n+1)^m$ type lists. The atypical union has probability at most $m/(4\sqrt n)$ and its one label still requires a legal fallback **at its actual posterior**. Bounded costs, strict mean slack and the finite-atom uniform choice of tolerance absorb this term. The limit follows by first taking the limsup at a fixed mixture and then taking the infimum over approximants. The joint consequence uses $\mathcal D=0$ only for independent primary and iid secondary data, and the product construction does not alter those secondary posteriors.

My small deterministic test partitions all 420 words of type $(2,4,2)$ into 42 nonempty cells. Order the four positions occupied by symbol 1 and order the complementary four. Let $J$ be the two ranks of the zeros in the latter list. The label is the union of positions of ranks $J$ in **both** lists. Swapping the two lists while keeping $J$ pairs words in that cell, giving posterior $(1/2,1/2,0)$ on the label's positions and $(0,1/2,1/2)$ elsewhere. The program verifies every count. A different ternary example at $\pi=(1/2,1/3,1/6)$ verifies a nonzero mean multiplier: with $q_i$ having mass $4/5$ at $i$ and $1/10$ elsewhere, $\lambda=\ln 8$ and $u=\ln\pi$ componentwise, the slack after centering at the optimal value is exactly $D(x\Vert q_i)$ where $i$ maximizes $x_i$. Weights $(10\pi_i-1)/7$ give the barycenter. Neither test replaces the asymptotic proof.

## GE3–GE4 addendum: private randomization and exact repair

These sections appeared during the pass. I read both proofs and the separate `repro/check_exact_split.py`, then tested a different finite split. I find the extension valid, including the distinction between relaxed costs at a boundary in GE3 and exact costs in GE4.

**GE3.** Fix the mixture before increasing $n$. A positive atom of zero entropy contributes no singular indicator block. For every nontrivial supported alphabet the centered indicators with one omitted give a positive definite block because a combination constant on the support must vanish at the omitted letter. Independence gives the block diagonal population Gram matrix. Erasing the bad mass $n^{-10}$ changes the matrix by at most $\sup\|F\|^2 n^{-10}=O(n^{-9})$ and loses vector mean $O(n^{-19/2})$. The inverse is bounded by the original minimum eigenvalue minus this perturbation, reciprocated, and the correcting factor is $1+O(n^{-9})$ **uniformly in the retained word**. By multiplication with the Gram matrix one restores the constant and all selected moments exactly, without adding positive support. The original candidate mixture, before discarding or altering anything, is precisely the product source. This yields the needed pointwise **upper** expectation, not control of every density ratio by one.

For a word the chord/Markov exponent divided by $L/B_n$ is at most
$$
-s(1+\varepsilon)+(s+s^2)(1+O(n^{-r})).
$$
For GE3 $(s,\varepsilon,r)=(1/(2n),2/n,9)$ the leading bound is $-3/(4n^2)$, stronger than $-1/(3n^2)$. For GE4 $(1/(4n^2),1/n^2,19)$ it is $-3/(16n^4)$, stronger than $-1/(10n^4)$. Thus the union over all source words is harmless for the two stated list lengths. In GE3 the residual mass after scaling good labels is at most $1-(1-1/n)/(1+2/n)=3/(n+2)$. It can have an arbitrary posterior. Its small probability does **not** replace the fallback hypothesis. GE3 never asserts exact feasibility of an arbitrary boundary without that extra cost allowance.

**GE4.** For any fixed finite full-support mixture, $y_a=(x_a-\pi/n)/(1-1/n)$ is eventually uniformly inside the simplex; no menu condition is imposed at this internal design distribution. The Gram and log-ratio constants can therefore be fixed as $n$ varies. In the second repair the empirical weights and Gram use the **same** good-candidate indicator and the same denominator $L$. The independent-candidate estimate at threshold $n^{-8}$ has exponent $\Omega(Ln^{-16})$ versus $O(n^2)$ tests. The perturbation of the mean has norm $O(n^{-15/2})$, and that of the Gram $O(n^{-7})$. The weight factor is $1+O(n^{-7})$, nonnegative, and substitution forces the constant and all one-site label frequencies exactly. Consequently $Q$ has all marginals $\pi$; its pointwise upper bound by $\Pi/(1-1/n)$ is sufficient, without any lower bound. The common residual $R_*$ is a probability measure with the same one-site marginals, so the unflagged row split has precisely the declared posterior at every positive label. Revealing the private randomness or the residual flag could destroy this. The all-point-mass, nonuniform counterexample to relaxing full support is sound: each positive label would have a unique source word, hence at least $m^n$ labels are needed.

If an optimal law with full-support atoms is given as an arbitrary measure, one can also justify the finite support convention without closing its support onto a zero face. In finite-dimensional moment space the barycenter is in the closure of the convex hull of the realized points. A barycenter in its relative interior lies inside a small enclosing simplex of hull points by approximating the vertices within that affine hull. At a relative boundary a supporting affine functional is nonnegative with mean zero, so the measure lives almost surely on its equality hyperplane. Repeat in smaller affine dimension. This gives a finite representation by the original points; subsequent weight elimination is as in GE2.

**Independent finite witness.** For a product law with positive coordinates and a word $t$ of mass $p$, delete $t$ and set
$$
K(t,z)=1-n+\sum_i\frac{1_{\{t_i=z_i\}}}{P_i(t_i)},\qquad
P'(z)=1_{\{z\ne t\}}P(z)\left[1+\frac{pK(t,z)}{1-pK(t,t)}\right].
$$
This is a rank-one instance of the Gram correction when the denominator and new weights are positive: $E_P K=1$ and $E_P[1_{\{Z_i=v\}}K]=1_{\{t_i=v\}}$, so deletion and correction cancel on each moment. In `exact_split()` the first deletion from uniform four-bit candidate words is the all-zero label. For each remaining label remove its matching source word from the product with match probability $3/5$ and repair by the formula. The 15 resulting labels have a mixture $Q$ with $\max Q/\Pi=64/55$. Scaling by $55/64$ leaves one fallback of mass $9/64$. Alternatively sharing the residual with $\alpha=1/4$ gives exact match probability $23/40$ at every position of each label with no fallback, positive kernels, and all 16 row sums one. This uses no author linear solver. The author's separate eight-bit, 128-label test and sparse support test also passed; they check different repairs, not the asymptotic concentration.

## BK8d and ED3b: coupling the same decision and the same context

**BK8d.** The policy does not learn the world from the observation law. Conditional on activation let $q$ be completion of all designated columns, or completion **and answering** for shared reports. If $p$ is the start probability, independence before the first read gives $p\ge q$. The expected charge is at least $c_1 p+a(C_k-c_1)q\ge qC$. Every noncompleted history has a uniform posterior in the first world; this statement is about the cylinder of an observed history, not a selection conditional on being correct. In the second world every affordable history is blind. The positive-world gain cannot exceed $a q(x-t_0)$, and the second world's additional answering penalty is at least $aq(t_0-1/m)$ if reports are shared. Equalizing the resulting two affine regrets is attained by mixing start/stop at the root, completing on activation and using the stated reports. This proof also covers $c_1=0$ and $t_0=1/m$ when the positive-value premise holds. It should not be applied to a multitarget or multi-active-branch objective without redoing the selection argument.

For an independent lower check I integrated the two priors over all 54 observations of the ternary pair, then optimized by backward induction over every admissible first and second address. For each protocol price $J=c_1,C,D'$ respectively, the prior weight $J/(V+J)$ on the positive world gives weighted optimum zero and unavoidable weighted regret $VJ/(V+J)$. The root randomizations achieve the same three bounds $7/400$, $21/640$, $91/2400$. In the costless binary example the hidden world remains uniform. Under the $3/5,2/5$ prior only the first pair gives nonzero gain, with success $4/5$; the equalizer has risks $\ln(5/4)$ relative to both optimized values. The first-world log optimum is a supremum if strict positivity of reports is required. This distinction is already in BK8.

**ED3b.** Write $r_w$ for Bayes error after the extra experiment averaged at context $w$. Entropy gives $2\ln2\,E r_W\le H_{\rm rem}\le E h(r_W)$, and $r_w\le e_w$. Above $2\ln2\,D_W$ a common mixture of the no-gain chord and no information realizes the required entropy with zero gain; below it mix the chord and full revelation. If the corresponding endpoint entropies coincide no division by a zero interval is needed. For the other extremum let $u_w=\min(e_w,t)$. At $e_w=0$ both $r_w$ and $u_w$ are zero; otherwise the concave tangent and $r_w\le e_w$ give
$$
h(r_w)-h(u_w)\le h'(t)(r_w-u_w).
$$
The cap case uses a **negative** increment and the larger derivative. For $0<t<1/2$ averaging forces $E r_W\ge E u_W$. The two-posterior mixtures with folded error $u_w$ realize equality; at the endpoints use constant or revealing experiments. The equation need not specify a unique $t$ when all caps bind, but it specifies the same folded errors. Mixtures of the extremizers preserve total information because the mixture coin is observed and independent. The radius factor $2\rho\sigma$ presumes pointwise protected independent blocks and a mean signed response, not a single shared Euclidean norm or leafwise truth matching.

The replay tests caps $(0,2,4,6)/12$ and weights $(1,2,3,4)/10$, both entropy regimes, and all denominator-12 folded-error vectors. In the resolved-half example it verifies exactly
$h(1/4)-(\ln2-h(2/5))/2>h(1/5)$.
This contradiction to naive pooling uses a fixed resolved sign. If the resolved half itself is symmetrically split between signs, a pooled prior of $1/2$ is a different example.

**BK8e addendum.** In the later priced-log extension each activated completion has a shift of $(1-z)p+zx$ under the mixture with first-world weight $z$. Before completion, missing a required symbol leaves the target uniform, including in the hidden world at depth $k$. Thus the weighted optimum is $[f(z)-C]_+$ as a supremum. The regret lower envelope to maximize is linear increasing before $f(z)=C$, then strictly concave with derivative $V-f'(z)$. Strict convexity gives $f'(1-)>f(1)>0$ and $f'(1-)>V$ even if the derivative is infinite. The optimum is at the displayed maximum of the two roots, including $C=0$ when $z_0=0$. The proposed common reports are strictly positive because $z_*<1$. The independent replay for the priced binary example finds $\exp(10G_{\rm vis})=4$ and $\exp(10G_{\rm hid})=1/8$ for the full plan with those common reports. Their $3/5,2/5$ mixture is zero in log gain, their difference is $\ln2/2$, and $\exp(10V)=5^5/4^4$. Hence mixing the plan with probability $h(1/5)/\ln2$ does equalize both regrets at $3h(1/5)/10$.

## GX1–GX3: physical observation versus the archive cut

**Frame prior and accessible data.** The pre-pilot record must include the primary vote, pre-panel context and panel outcome. Fresh independent pilots cannot update the old target except by the new output multiplier. Exposing all $P$ pilots is a valid comparison because a shorter stopping rule can be simulated; this would not authorize free extra paid work in a different cost model. The sufficient Gaussian sum and the uniform prior give a pathwise covariant posterior mean (zero at a zero sum). The posterior target mean factors; disk projection gives the optimal conditional squared error. Invariance transmits this expected loss to every fixed frame, so its Haar average is also minimax. If $\lambda=0$ the distortion is one. At $P=0$ the posterior frame mean is zero, $\Delta_g=1$, and no expression dividing by $1-\Delta_g$ is needed. For positive $P\Gamma$ the stated covariance rules out a zero posterior almost surely. The derivative bound on $u\mapsto\psi(\sqrt u)$ gives the two comparisons after integration.

**Continuum-coefficient counterexample.** Let each raw bank cell include its noiseless sign and an independent real uniform mark $U_1$ or $U_2$. Append to the label the flag $1_{\{Z_i(U_1-U_2)>0\}}$, in addition to any primary sign data needed to meet the endpoints. The reader can acquire $U_1$ with a survivor probe on the appropriate side. Conditional on flag one and $U_1=u$, the posterior probability of the positive calibration sign is $u$, hence its mean is $2u-1$. With no panel and $\lambda=1$, the strictly convex optimum for a useful pilot is not given by a finite list of pre-pilot coefficients. This does not contradict a finite list for the independent constructive hard-sign code. The revised measurable-rule formulation is appropriate. My replay also checks a four-root equivariant **discrete** pilot with two observed reliability levels to isolate the clipping and factorization algebra from Gaussian integration.

**GX2.** At half-chord $v$ the equal-prior discrimination error is $\mathsf Q(\sqrt{2s_g}v)$, since the two real projected means differ by $2\sqrt{s_g}v$ at variance $1/2$. A wrong nearest-frame assignment requires squared error at least $v^2$, and both frame risks of the posterior mean are equal, proving the lower bound. The small-$x$ discrete chord selection gives $v\ge1/(2\sqrt{1+s_g})$, $s_gv^2\le1$, including odd $M$ and $M=2$. In the high-$x$ regime a wrong root at half-chord $v_j$ has error $4v_j^2$, with at most two such candidates, explaining the factor eight. Relative to the first term, the remaining series is dominated uniformly by a summable Gaussian sequence, not a factor $M$. For the circle the projected phase estimator has scaled squared error bounded by $4|W|^2$, converging pointwise at frame one to $(\operatorname{Im}W)^2$. Orthogonality subtracts $E(1-V)^2\le E|g-\hat g|^4/4=O(s_g^{-2})$, so the leading $1/2$ is not the complex-noise variance one. An independent Gaussian $C_2$ and circle check is below.

**GX3.** The two cuts must use the same code, but may use different analytical side information. Given the actual raw banks $O$, the label can transmit secondary information not counted by $I(O;M\mid R)$. The Markov condition on $V_i$ gives
$$
H(M\mid O,R)\ge\sum_i I(Z_i;V_i)\ge n\mathsf R_G.
$$
No differential entropy of $O$ is used. The triangular contraction is applied to the surviving **raw observations**, not their latent signs after conditioning on a mixed label. From both directions and entropy concavity,
$n r_{\rm pair}(p,q)\le c_s I(O;M\mid R)$.
The denominator is thus only on the primary term. The independent check uses two BSC$(1/8)$ raw cells $i,j$ and a mixed label $(i\oplus j,i\lor Z)$ in binary notation. Both side cuts, the strict entropy contraction at $c_s=3/4$, and the charge $H(M\mid O)=\tfrac12\ln 2$ hold exactly.

For the depth cut, pre-sampled potential observations for each sign form an independent table $T'$. The augmented clean comparator has access to this table, but the real reader, its posterior and its test are **not** replaced by the comparator's. The conditional information argument still lower-bounds $H(M\mid S,T',R)$ using the original $V_i$. Given that tape, each actual probe is simulated by one clean probe; a repeated address can be cached. The clean endpoint comparator can ignore the extra data, so its errors can only improve. Subtracting its zero-read centers by bit flips gives the two marginal AR1K references; full-read centers give the conditional references. AR1K admits this background and uses the same pathwise cap and noncritical gap. Thus the two independent lower charges combine by a maximum, not by adding two unproved exact excesses. For small sensor error $\vartheta$, $c_s=1-2\vartheta$ and $r_{\rm pair}$ is bounded away from zero in the chosen neighborhood. Therefore the maximum controls the **sum in order**, losing at most an absolute factor of two on the two positive excesses.

The constructive hard statistic must actually be invariant and symmetric. Its independent flips justify $z\mapsto(z-\vartheta)/(1-2\vartheta)$ only for this construction, not for arbitrary raw algorithms. The transformed endpoints stay interior for sufficiently small $\vartheta$; the local decoder's transformed error is at most $q\le b+\tau$. FW6's posterior controls apply because the primary code is independent in the construction. The statement does not establish a universal pilot penalty, a result for a shared-nuisance raw front end, or necessity of disjoint phase budgets under free interleaving.

## GX4 and GX4b: contact, transitions and uniform implementation

I tested whether another read bias or an interior stop could undercut the advertised two-atom contact. Put $b_0=3/5$, $t=2/5$, $F(v)=\Phi(\sqrt v)$, $U=1/[2(1-\Delta_g)]$. Required reliability is $3/5$ and required squared mean is $U$. The read has reliability $t$ and squared mean at most $b_0^2+\kappa z^2$, with
$\kappa=(1-b_0^2)^2/(1-b_0^2 t^2)$; equality at zero is enough. A stop at $m$ with weight $1/[5(m-t)]$ and the remaining mass reading at zero attains reliability exactly and squared mean $A(m)=b_0^2+(m^2-b_0^2)/(5(m-t))$. Its derivative $A'$ is strictly positive, as stated. The stop-only bound is Jensen for the strictly convex increasing $F$; bias $\sqrt U\ge1/\sqrt 2>b_0$ is always a sound stop when $U\le1$.

For the full panel use a support plane pricing reliability and squared mean by $\alpha,\chi$. Stationarity at $m$ and equality of the stop value and the zero-read-bias value give
$$
\chi=\frac{(m-t)\Phi'(m)-\Phi(m)}{(m-t)^2+b_0^2-t^2},\qquad
\alpha=\Phi'(m)-2m\chi.
$$
The numerator of $\chi$ increases from a strictly positive value at $4/5$. The sign of $\alpha$ is the opposite of the sign of $(v-b_0^2)F'(v)-F(v)$ at $v=m^2$, which increases strictly from a negative value to infinity. At its unique zero $m_c$ the slope is **$F'(m_c^2)$**. Up to this point $\chi\le F'(.97^2)<1.1$ and $1.1\kappa<1/2$, so $\Phi(z)\ge z^2/2$ excludes every positive read bias as a better dual point. For stops it would be wrong to use $1-2\chi>0$ on the entire range. Instead $\operatorname{atanh}z-\alpha-2\chi z$ is strictly convex on $[0,1)$, nonpositive at zero and zero at $m$. Interpolation gives a negative derivative of the stop objective on $(0,m)$ and increasing secant slopes give strict positivity on $(m,1)$. The support is global.

From $U_c=A(m_c)$ to $m_c^2$ take stop weight $(U-b_0^2)/(m_c^2-b_0^2)$ at $m_c$, still reading at zero otherwise. The same support has $\alpha=0$; reliability only improves. For $m_c^2<U<1$ use the tangent of $F$ at $U$: everywhere to the left of $m_c^2$ it lies below the old tangent, by strict convexity, and all read second moments lie there. Thus a single stop at $\sqrt U$ is optimal. At $U=1$ exact records are necessary; $U>1$ is infeasible. These arguments prove the transitions analytically and join continuously. The derivative of optimal cost in $U$ on the first branch is $\chi$ by division of derivatives, so the coefficient of $\Delta_g$ at zero is $\chi(4/5)/2>0$. On the stated small interval the positive derivative is bounded above and below. This verifies the frame term in GX4a and the sign of the $-\tfrac12\ln\ln(1/s)$ correction for fixed finite group order (invert $x+\ln(1+\sqrt x)$).

For independent numerical certification I used the positive series
$$
\Phi'(x)=\sum_{k\ge1}\frac{x^{2k-1}}{2k-1},
\qquad
\Phi(x)=\sum_{k\ge1}\frac{x^{2k}}{2k(2k-1)}.
$$
After $N$ terms the first remainder is at most $E=x^{2N+1}/[(2N+1)(1-x^2)]$ and the second at most $xE/(2N+2)$. The replay evaluates outward on a $10^{-36}$ grid with up to 550 terms and signs the two endpoints directly. It gives
$$
\begin{array}{c|c}
m_c &[.96732681109376,\ .96732681109377]\\
U_c &[.56295926376223,\ .56295926376224]\\
1-1/(2U_c)&[.11183626918487,\ .11183626918489]\\
1-1/(2m_c^2)&[.46565278027045,\ .46565278027047].
\end{array}
$$

**Uniformity challenge.** A vanishing read-block fraction or a stop bias tending to one would invalidate a verbatim fixed-interior shell estimate. The new one-sided construction avoids both. In each explicit optimal law the stop weight $w\ge1/3$ and stop bias $m\ge1/\sqrt 2$. Allocate $l=\lceil nw\rceil$ and take $j=\lfloor l(1-m)/2\rfloor-1$. When $j<20$, transmitting those signs exactly adds at most $l h(21/l)=O(\ln l)$ for large $l$, including $j=-1$. Otherwise $\binom lj\ge\binom l{20}\ge(l/20)^{20}$. The expected mismatch count at a coordinate after the first degree balancing is at least
$$
\frac{20}{l}\frac{(l/20)^{20}}{(1+l^{-2})(l^8+1)}=\Omega(l^{11}).
$$
Thus the second union bound has exponent $\Omega(l^7)$ against a log number of tests $O(l+\ln l)$. Each actual mismatch is at most $j/l+10/l^2\le(1-m)/2$; the ideal rounding loss in entropy is bounded by $h(2/l)$. Stop reliability and squared mean both improve under either upward rounding, and the unencoded read positions have exactly zero prior bias by independence. The construction needs no uniform positive slack in the edit tolerance. The integer test includes $m=1$, $m=1-1/n$ and $w=1-1/n$.

## Independent physical intervals and audit of the author's arithmetic

### Gaussian binary frame

As a check of GX2a beyond a few chord lengths, set $G=C_2$ and $s=s_g>0$. The real part of the sufficient observation has density $e^{-s-x^2}\cosh(2\sqrt s\,x)/\sqrt\pi$, posterior mean $\tanh(2\sqrt s\,x)$ and posterior variance $\operatorname{sech}^2(2\sqrt s\,x)$. Thus
$$
J_s=\sqrt{\pi s}\,e^s\Delta_g=\int_0^\infty e^{-y^2/(4s)}\operatorname{sech}(y)\,dy.
$$
Substitution $u=e^{-y}$ gives $\int_0^\infty\operatorname{sech}(y)\,dy=\pi/2$. Since $\operatorname{sech}(y)\le2e^{-y}$ and $1-e^{-z}\le z$, two integrations by parts give $0\le\pi/2-J_s\le1/s$. This independently checks the high-resolution order and its normalization in this case.

The program uses lower/right and upper/left rectangles of width $1/256$ through 16 and adds at most $2e^{-16}$ to the upper tail. It propagates $e^{-y}$ and $e^{-y^2/(4s)}$ by positive products (successive differences of squares are odd), uses $\operatorname{sech} y=2e^{-y}/(1+e^{-2y})$ increasing in $e^{-y}$, and encloses each small exponential by consecutive alternating polynomials of degrees 51 and 52. For $\pi$, use $4(\arctan(1/2)+\arctan(1/3))$ by tangent addition and the alternating series from integrating the geometric series. At $s=1/16,1,4,16,100$ respectively the certified $10^6 J_s$ intervals are $[416966,420874]$, $[1111099,1115006]$, $[1386978,1390885]$, $[1513363,1517271]$, $[1559299,1563206]$. This check is not a replacement for the uniform-in-$M$ argument.

### Circle at linear pilot SNR 32: a different certified integral

I did not reuse the author's Poisson/gamma survival calculation. Let $x=|U|^2$, $u=32x$ and define
$$
B(u)=\sum_{k\ge0}\frac{u^k}{(k!)^2},\qquad
C(u)=\sum_{k\ge0}\frac{\binom{2k}{k}}{k+1}\frac{u^k}{(k!)^2}.
$$
By multiplying series, the coefficient of $u^k$ times $(k!)^2$ in $I_0(2\sqrt u)^2-I_1(2\sqrt u)^2$ is
$\sum_j\binom kj^2-\sum_j\binom kj\binom k{j+1}
=\binom{2k}k-\binom{2k}{k-1}=\binom{2k}k/(k+1)$,
where the convolution follows from $(1+z)^{2k}$. Thus polar integration of the squared posterior error gives
$$
\Delta_g=\int_0^\infty f(x)\,dx,\qquad f(x)=e^{-32-x}C(32x)/B(32x).
$$
All coefficients are positive; in particular the ratio avoids subtraction of nearly equal large Bessel squares. Since the integrand is a density times a conditional loss at most one, omitting $x<1$ and $x>128$ costs at most $e^{-21}+e^{-32}<10^{-9}$ from the complex Gaussian tail and reverse triangle inequality. The replay uses $e>27/10$ from the exponential series.

Here is my explicit quadrature error bound. Write $P(x)=\sum a_k x^k$ for $B(32x)$ or $C(32x)$. Then $k^2a_k\le A a_{k-1}$ with $A=32$ or $128$, respectively, since successive Catalan ratios are below four. With $(k)_j$ a falling factorial, $(k)_j^2 a_k\le A^j a_{k-j}$. Cauchy–Schwarz under probabilities $a_k x^k/P(x)$ yields
$$
0\le P^{(j)}(x)/P(x)\le (A/x)^{j/2}.
$$
Termwise derivatives are justified by the factorial denominators. On any interval with $b^2 x\ge32$, differentiate $fB=e^{-32-x}C$ to get $|f^{(j)}|\le M_j f$ inductively from
$$
M_0=1,\quad
M_j=(1+2b)^j+\sum_{i=1}^j\binom ji b^i M_{j-i}.
$$
Use $(x_{\min},x_{\max},b,1/h)$ equal to $(1,2,6,256)$, $(2,8,4,128)$, $(8,32,2,64)$ and $(32,128,1,64)$. On a panel of width $2h$ the ratio $\sup f/\inf f\le e^{2h M_1}\le2$ since $2hM_1\le1/2$. The Simpson rule integrates the cubic Taylor polynomial about the midpoint exactly. The integrated remainder and the quadrature remainder are at most $h^5\sup|f^{(4)}|/60$ and $h^5\sup|f^{(4)}|/36$. Divide their sum by at least $2h\inf f$ to get a relative error
$\epsilon=(2/45)M_4 h^4<1/50000$.
The same bound holds on summing these panels on each interval. Hence if the quadrature sum belongs to $[L,H]$ the true integral on that interval lies in $[L/(1+\epsilon),H/(1-\epsilon)]$.

The program stops both positive series at index 200; the next and following ratios are at most $4(32)(128)/201^2<1/2$, so each tail is bounded by its last retained term. It uses $10^{-160}$ outward integer grids, exponentiating consecutive Taylor bounds of degrees 63 and 64 at $-h$. The resulting interval, then monotonic substitution into the rational $A(m)$ equation and the direct positive series for $\Phi$, certify
$$
\boxed{\Delta_g\in[.015752045,.015752364],\quad
m\in[.818223528,.818223913],\quad
\mathsf R_G\in[.185814082,.185814125].}
$$
All three are **strictly inside** the author's intervals, not merely overlapping them. These are integration and arithmetic checks at one SNR, not the derivation of the global asymptotic law.

### Review of author certificates

* `repro/check_general.py`: the GE1 illustration uses one normalized binary conditional law indexed by the label. The exponential entropy ledger and type-incidence counts are correct. Its signed binary tangent grid has zero centering price by symmetry; the asymmetric entropy equality alone is not a grid test of a nonzero centering multiplier. The independent ternary test above exercises that price, and the 420-word assignment tests true posteriors with structural zeros.
* `repro/check_physical.py`: checked the alternating exponential brackets, scaled outward products, residual Poisson mass, finite gamma survival identity, Bessel tail ratios, interval-probability differences, use of loss monotonicity, contribution beyond 128, monotone rate bisection and the transition routine. The upper interval sums can be loose but are one-sided in the correct direction. Overlap tests for theoretical equalities are consistency checks, not proofs. The short chord loop only checks selected low-$x$ inequalities; the actual Gaussian binary integral above probes both regimes. No reliance on a numerical optimizer or on special-function library values is needed.

### Replay

Run from the project root, without optimization:

```text
python -B -X utf8 repro/check_general.py
python -B -X utf8 repro/check_exact_split.py
python -B -X utf8 repro/check_physical.py
python -B -X utf8 repro/check_audit_joint.py
```

All four completed with assertions active. The independent script uses only integers and rational arithmetic, including outward products and Taylor/series tails; it changes no source files. A finite replay is evidence against sign, normalization and implementation errors, not a certificate of all quantifiers without the proofs above.
