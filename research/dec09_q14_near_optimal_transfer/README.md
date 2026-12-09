# Q14: A matched training view must earn a one-bit transfer margin

**Decision.** Don't fund more held-view coverage based only on predictive score or the conditioning of an uncompressed view operator. In this full-support two-mode fixture, two policies with **the same probe counts, the same one-bit cache and the same entire optimal Brier-score distribution** give 100% vs 50% on the same held physical sign. Every orientation-blind mix has an exact optimum that fails on at least one stratum. A matched policy under the same count quota has a positive and sharp score margin against such failure. The distinction is closeness to the **one-bit optimum**, not closeness to the full-record optimum.

This is an exact population calculation for a proposed synthetic civilian coherent-receiver fixture. It is not a fitted RF or host result, a finite-sample confidence interval, or a Stage 10 acceptance claim.

## 1. Protocol and loss

A controlled coherent source has two signed real modes $U,V\in\{-1,1\}$, independent fair signs given physical orientation/configuration $G=g$, of training mass $\pi_g>0$. The calibrated old coherent record $X$ resolves both modes. They could be calibrated orthogonal polarizations transported to the old coherent receiver with a shared phase reference. Before the late query the encoder keeps a binary label $C$. Known setting $g$ is supplied by a provenance/calibration receipt to the encoder and both heads in **every** arm; it is independent of the signs in the fixture, but not an unpriced extra old payload. If no such out-of-band receipt is available, budget its measurement/storage and re-enumerate the admissible encoder. A private random encoder draw is not supplied to either head. No old raw values are revisited, no task label reaches the predictive head, and there is no session or filename proxy.

For each example independently choose a held view $j$ from a fixed finite legal menu with predeclared weights $w_{g,j}$. The choice may use certified $g$, but is independent of $U,V,X,C$ conditional on $g$ (and occurs after freezing $C$). One independent same-state coherent acquisition supplies a binary sign $Y$ with conditional mean $a_{g,j}U+b_{g,j}V$. For instance, perform this physically calibrated signed linear combination, add fresh independent unit-uniform dither on $[-1,1]$, threshold at zero, and retain the sign. Assume $|a_{g,j}|+|b_{g,j}|<1$ so both replies are possible in every state. Neither the dither nor the view reply is known when retaining the bit. The **view identity and its signed calibration** are known to the prediction head; the dither is not. Reading the same digital waveform twice is not a physical implementation of this acquisition schedule.

Training risk $R$ is vector Brier (two-class squared norm, so a single probability's squared error is doubled), under the stipulated population and known $(g,j)$ with fully flexible heads. Late task: give sign $U$, calibrated by an independent reference if deployed, without giving that reference to the readout. Here an independent exact toy oracle fixes its label; no acquisition is claimed. Report $e_g$, the **Bayes classification error within $g$** for the frozen one-bit code; this is retry-free and does not include a later observation or the encoder's private seed. This task is deliberately about one physical direction that is not given as a training label. Physical correctness of the reference and the conditional independence in a real collection have to be separately established.

Define the per-stratum view Gram
$$
H_g=\sum_jw_{g,j}(a_{g,j},b_{g,j})^\top(a_{g,j},b_{g,j})
    =\begin{pmatrix}A_g&C_g\\C_g&B_g\end{pmatrix}.
$$
Write $q=(q_{++},q_{+-},q_{-+},q_{--})$ for the four probabilities of storing bit 1 in one stratum (no shared seed), $P=\sum q$, $d=q_{++}+q_{+-}-q_{-+}-q_{--}$, and $v=q_{++}+q_{-+}-q_{+-}-q_{--}$. Bayes Brier and Bayes held sign error are
$$
 R_g(q)=\tfrac12(1-J_H(q)),\qquad e_g(q)=\tfrac12-|d|/4,\qquad
 J_H(q)=\frac{A d^2+2C dv+Bv^2}{P(4-P)}.
$$
Set $J_H=0$ at the two constant-code endpoints. Indeed the conditional means of $(U,V)$ at bit 1 and bit 0 are $(d,v)/P$ and $-(d,v)/(4-P)$ with probabilities $P/4$ and $(4-P)/4$. The Bayes Brier loss for a conditional binary sign mean $m$ is $(1-m^2)/2$. Summing the two majority masses for $U$ gives its error. The full-record prediction loss is $(1-A-B)/2$, still strictly positive under the stated full-support assumption. It is **not** the calibration baseline for a one-bit optimizer.

## 2. Exact margin against bad transfer, including hidden randomization

For one stratum let $M(H)=\max\{A,B,(A+B+2|C|)/3\}$. The best one-bit Brier loss is $(1-M(H))/2$. To compute the best achievable training score **subject to Bayes held error at least $\rho$** ($0\le\rho\le 1/2$), put $z=2-4\rho$, $c=|C|$, and $S=(A+B+2c)/3$. The exact largest recapture is
$$
F_H(z)=\begin{cases}
 B, & z=0,\\
 \max\left\{B,\ \frac{(A+B+2c)z}{4-z},\
 \frac{Az^2+2cz(2-z)+B(2-z)^2}{4-z^2}\right\}, & 0<z\le 1,\\
 \max\left\{B,\ S,\
 \frac{Az^2+2cz(2-z)+B(2-z)^2}{z(4-z)}\right\}, & 1<z\le 2 .
\end{cases}
$$
In particular $F_H(2)=M(H)$. At chance, $F_H(0)=B$, so the gap against exact erasure is $(M-B)/2$, not a minimum singular value. At strictly positive tolerance a hidden randomized encoder can always occasionally flip an otherwise lossless $U$ bit; zero held error does not follow from a positive Brier allowance. Deterministic-only maps have their own discrete frontier $e\in\{0,1/4,1/2\}$, not this clipped curve.

**Proof and attainability.** For $u=(d,v)$ and the positive semidefinite matrix $H$,
$$
J_H=\tfrac14(u^\top H u/P+u^\top H u/(4-P)).
$$
Each quadratic-over-linear term is convex by weighted Cauchy-Schwarz; endpoint values are continuous since $|d|,|v|\le\min(P,4-P)$. For example the algebraic numerator identity for the scalar inequality is $(rp+sq)(rq x^2+sp y^2)-pq(rx+sy)^2=rs(qx-py)^2$; diagonalize $H$ or sum over actual view directions. Thus the maximum over the cube clipped by $-z\le d\le z$ is attained at a cube vertex still inside the strip or a strip boundary crossing a cube edge. If two box coordinates are fractional, move them in a signed opposite direction preserving $d$, so this is not an extreme point.

Complement bit labels to consider $d\ge0$. The cube has constant maps (score 0), balanced splits along either sign or their product (scores $A,B,0$), and singleton/complement splits (score $(A+B\pm2C)/3$). No other deterministic bit encoders exist. For $0<z<1$, the crossed edges start at $d=0$ and end at $d=1$:
1. constant to singleton gives $P=z$ or $4-z$ and $|v|=z$;
2. $V$ split to singleton gives $P=2\pm z$ and $|v|=2-z$;
3. product split to singleton gives $P=2\pm z$ and $|v|=z$, dominated by (1), since $(4-z^2)-z(4-z)=4(1-z)\ge0$.

For $1<z<2$ the crossed edges are singleton to $U$ split, with $P=z$ or $4-z$, $|v|=2-z$. A sign flip of $V$ in a legal code reflects the corresponding edge, so the maximizing cross term has sign $|C|$. These endpoints and intersections all are available channels. When $d=0$, the conditional mean of $U$ is identically 0, and $J_H=B E[(E[V\mid C])^2]\le B$ with equality storing $V$; at $z=1,2$ the edge limits agree with included vertices. This proof uses optimization over the **hidden** binary channel, not weighted scores given an extra publicly known time-sharing coin. A shared seed available to both heads would be a different protocol.

For multiple strata $R_*=\sum_g\pi_g(1-M(H_g))/2$ is the global optimum when the same encoder may branch on the known $g$. Then
$$
\inf_{\max_g e_g\ge\rho} (R-R_*) =
 \min_g \frac{\pi_g}{2}\,[M(H_g)-F_{H_g}(2-4\rho)] .
$$
The inequality follows by selecting any failing $g$; equality sets every other channel to a local optimum and uses one maximizing clipped-cube vertex in that $g$. Every infimum here is attained. A strict training allowance below the right side forces $e_g<\rho$ in all strata, including for suboptimal prediction heads scoring within that allowance; equality is not safe. Note the explicit factor $\pi_g$ even when each view direction is well calibrated. This controls Bayes transfer of old information, not competence of a given frozen head asked to use it.

## 3. Exact equal-cost design and a scores-only falsifier

Use two settings, each with a sign variant $J=\pm1$ chosen fairly and available to the head. Let real amplitudes $\alpha>\beta>0$ with $\alpha+\beta<1$. In $g=0$, setting 0 realizes $\alpha U+J\beta V$ and setting 1 realizes $\beta U+J\alpha V$; in $g=1$, their magnitudes are swapped (a certified relative quarter turn of the mode axes, with any known polarity corrected). Both policies have access to the same four signed settings in either orientation and take **one** dithered scalar acquisition per example. Sign averaging makes $H$ diagonal, and the smaller eigenvalue is always at least $\beta^2$ regardless of setting weights, even when a policy selects only one setting. This uses calibrated physical loadings, not unknown record identity or leaking the true sign to the acquisition policy.

Let $w$ be the setting 0 probability of an orientation-blind policy. $A_g-B_g$ are $D(2w-1)$ and $-D(2w-1)$, with $D=\alpha^2-\beta^2>0$. Since $C=0$, the one-bit optimum stores the sign with larger diagonal loading (a tie allows either). Therefore **no** such mix, even with no count quota and perfect population optimization, forces better-than-chance transfer in both orientations. Both signs are nevertheless visible in all of the corresponding full-record measurement kernels. A separate policy conditioned on certified $g$ can fix this without any additional acquisition.

Let $x_g$ be the probability of selecting the setting that favors $U$ in stratum $g$ and fix the overall setting 0 fraction $h$. Set $d_g=D\pi_g(x_g-1/2)$ and $m_g=D\pi_g/2$. The quota means $d_0-d_1=k=D(h-1/2)$ and $-m_g\le d_g\le m_g$. A positive $d_g$ is exactly the **pooled-risk** excess needed to reach chance in that stratum; a nonpositive value indicates chance is already optimal there. Thus maximize $\min(d_0,d_1)$ to obtain the sharp positive margin when it exists. It is
$$
 T(h)=\min(m_1,m_0-k)+\min(k,0),
$$
clipped at zero as a failure margin. To verify, maximize $d_1$ under the two upper bounds by taking $d_1=\min(m_1,m_0-k)$; then $d_0=d_1+k$. The lower bounds hold since any $h\in[0,1]$ gives $|k|\le m_0+m_1$. The positive regime is exactly $-m_1<k<m_0$. For a balanced count ($h=1/2$), the best robust margin is $\frac{D}{2}\min(\pi_0,\pi_1)$. Favor $U$ everywhere in the rare orientation and only fraction $1/2+\min(\pi_0,\pi_1)/(2\max(\pi_0,\pi_1))$ in the other. The balanced $J$ schedule can keep the same global counts for all four variants. These are population quotas (or a stratified schedule of counts attaining them when integral), not estimates obtained by adapting to the hidden signs.

**Concrete control.** With $\pi_0=\pi_1=1/2$, $\alpha=2/3$, $\beta=1/6$ the matched policy always favors $U$ and the antimatch always favors $V$. They both have the same setting and sign quotas, the same unordered per-stratum Gram spectrum, the same optimal Brier loss $5/18$, and the same entire optimal realized Brier-score distribution. To see the last equality analytically, the oracle predicted probability conditional on the optimized code is $(1\pm\alpha)/2$ with equal probabilities in either arm, and the reply conditional on that probability is Bernoulli of that probability. Neither arm achieves zero loss even from full $X$ (both full-record losses $19/72$). Yet matched optimal transfer error is 0 everywhere and antimatch is 1/2 everywhere. The blind balanced lottery has loss $55/144$ and zero worst-stratum margin. The matched margin is $5/48$ against a chance stratum, or $127/3456$ against any stratum with Bayes error at least $1/10$, with sharp failure examples at equality.

## 4. Which qualification would buy something?

A legal menu whose $H_g$ matrices are well conditioned can still be useless at the paid bottleneck. Pre-register the held direction, stratum weights, allowed settings, and which calibration determines the loading axes. Before paying for broad predictive training, measure signed loadings on separately matched same-state references within each orientation, report calibration uncertainty, and test an orientation-blind schedule **and** a physically oriented schedule at the same total reads and bit count. Do not let retrospective sign labels select the view. Use a robust lower bound with estimation error on the risk margin, not the plug-in formula as a finite-sample guarantee. Check the worst held stratum separately; report the fixed reference cost and any extra old bits. Certification against all strata degrades proportionally to the rare stratum's weight if only pooled training tolerance is monitored.

For this class an allocation is computable before training: at a chosen late-error tolerance $\rho$, require that $U$ be an optimal row ($A_g\ge B_g$ and $3A_g\ge A_g+B_g\pm2C_g$). Under this restriction the maximum of the displayed exact margins over allowed view allocations with linear quotas/cost caps is a linear program: maximize $t$ subject to $2t\le\pi_g(A_g-f_{g,i})$ for every candidate expression $f_{g,i}$ in $F_H(2-4\rho)$ and both signs in place of $|C_g|$. The expressions are affine in $H_g$ at fixed $\rho$; include the endpoints directly. The LP is exact among allocations making $U$ optimal; it does not exclude other allocations whose best codes already have nonzero transfer error. This is a design rule for these calibrated signed modes, not a claim that a real RF model necessarily has this alphabet, distribution, independence, or exact heads.

## Relation to prior work and verification

- [Exact full-record predictive sufficiency](https://github.com/20171806011/EM-FloatFormer/commit/29307fa7d2587597a5f5ddfee646ee0d7b9229a9) already gives a weighted row-space transfer inequality and attenuation by $p\gamma^2$ for excess above **full X**. The present experiment has no kernel rank deficiency and concerns excess above a constrained optimum, including rare-stratum orientation and private random encoders.
- [Single-stratum one-bit objective conflict](https://github.com/20171806011/EM-FloatFormer/commit/28ff6e5f7dd446b9dfba4460d8b5eebc801a502d) already classifies deterministic single-stratum two-sign partitions. The new use is an all-private-channel clipped frontier, a paired score-law nonidentifiability experiment and exact allocation under shared count quotas, not a new enumeration of those partitions.
- [Deconfounded SSL/safe transfer](https://github.com/20171806011/EM-FloatFormer/blob/67d3ff766277cc1e664b1a362955fb010e974b7b/research/deconfounded_ssl_and_safe_transfer/README.md) studies file-level shortcut variation, linear bottlenecks and mismatch. Here every competing retained bit is physical and all strata have stated calibration.

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true NearOptimalViews.lean | cmp - lean-axioms.txt
! grep -qi sorry lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Lean 4.19.0 checks twelve algebra/finite facts: all 16 deterministic recapture upper bounds, scaled bounded-cell moments and chance-case square bound, complement invariance of moments, cancellation from opposite signed variants, sharp balanced and offset-quota upper and attaining masses, orientation-blind obstruction, clipped fractional-coordinate direction, and the quadratic-over-linear numerator identity. The real convex optimization, probabilistic modeling, sign-risk aggregation, and full LP reduction are written proofs, not an end-to-end Lean probability development. Rational CPU replay independently computes physical binary laws and Bayes heads, clips all cube edges rather than relying on the closed form, enumerates extra randomized-grid channels and quota designs, and checks score-law equivalence of the opposed optima. No real records, host/model calls or physical captures.
