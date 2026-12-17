# Choosing the injection layers under finite precision

## Conditional channel

Let $s<d$ denote the tap and injection sites. Condition on a query word $w$. Center the physical latent $X$ and write $P=\operatorname{Cov}(X\mid w)$. The tap gives $Z_s=H_s X+e_s$, with centered error uncorrelated with $X$ and covariance $R_s$. The adapter initializes a physical stream at $u_d=BZ_s$. The same $B$ serves every word, with rank at most $r$ and spectral norm at most $b$. The scale bound fixes the signal amplitude relative to downstream noise. For a nonzero background initialize with $u_d=u_d^0+BZ_s$ and include its correlations. Additional terminal observations can be stacked with $Y$ below.

Use column coordinates for vectorized states. A right action $S A$ has column action $A^\top\otimes I$. Subsequent steps are

$$
u_j=(F_j(w)+E_j)u_{j-1}+\xi_j,\qquad Y=D_wu_L+\eta.
$$

Keep token/layer maps in temporal order. Given the word and past (including $X,Z_s$), assume zero noise means, additive covariance $Q_j$, zero elementwise cross moments between $E_j$ and $\xi_j$, and a past-independent conditional moment operator $\mathcal V_j(M)=\mathbb E[E_j M E_j^\top\mid w,\mathrm{past}]$. Independent centered noises with finite second moments suffice. Read noise is centered and independent with covariance $V$. The decoder knows the word and estimates $t=a_w^\top X$ in squared loss. If only a compression of the word is known, center and compute terminal moments conditional on that compression.

## Variational law

Put $C_j=\operatorname{Cov}(u_j,X\mid w)$ and $M_j=\operatorname{Cov}(u_j\mid w)$. Then

$$
\begin{aligned}
C_d &= B H_s P, & M_d &= B(H_sP H_s^\top+R_s) B^\top,\\
C_j &= F_j C_{j-1},&
M_j &= F_j M_{j-1}F_j^\top+\mathcal V_j(M_{j-1})+Q_j.
\end{aligned}
$$

Put $K=D_w M_L D_w^\top+V$, $c=D_w C_L a_w$, and let $\mathcal D$ contain all site pairs permitted under the specified compute budget. The optimal affine-decoding pair and its risk satisfy

$$
G(s,d)=\sup_{\operatorname{rank} B\le r,\;\|B\|_2\le b}
\mathbb E_w[c^\top K^\dagger c],\qquad
(s^*,d^*)\in\arg\max_{(s,d)\in\mathcal D}G(s,d),\qquad
R^*=\mathbb E_w[a_w^\top P a_w]-\max G .
$$

Assume finite word support and $V\succ0$ for attainment. Otherwise the risk expression holds with suprema whenever the moments exist. For a cost in squared-error units subtract the pair cost from $G$. Here $g=c^\top K^\dagger c$ and $v_t=a_w^\top P a_w>0$ give effective linear SNR $g/(v_t-g)$, with infinity at perfect recovery. Moving the destination past a query-dependent operation removes a factor from $D_w F_L\cdots F_{d+1}B H_s P a_w$. This can destroy task alignment while shortening the noisy suffix.

**Proof.** Expand the two conditional moments and take expectations given the past. All cross-noise terms vanish. The multiplicative-noise operator acts on the entire second moment, including the signal. For a readout coefficient $z$, risk is $a_w^\top P a_w-2z^\top c+z^\top Kz$. Every vector in $\ker K$ yields a zero-variance centered readout and is orthogonal to $c$. Completing the square gives $z=K^\dagger c$. The common adapter is optimized outside the word expectation. Under the stated attainment hypotheses the objective is continuous on a compact set. Under joint conditional Gaussianity this is also Bayes risk. Multiplicative noise need not preserve Gaussianity. For an unrestricted decoder with known joint law, total variance gives the exact analogous gain $\sup_B \mathbb E_w[\operatorname{Var}(\mathbb E[t\mid Y,w]\mid w)]$.

## A sharp early/late switch

Take one tap $X\sim N(0,I_2)$, words $w=\pm$ equiprobable independently of $X$, $u_\pm=(1,\pm1)^\top/\sqrt2$, $e=(1,0)^\top$. Write $P_v=vv^\top$. Let $F_1=P_{u_w}, F_2=P_e$, target $t=u_w^\top X$, and read $e^\top$ with additive variance $N>0$. These are legal delta transitions at $\alpha=\beta=1$ with unit keys perpendicular to the retained lines. Their commutator norm is $1/2$. Use $r=2,b=1$. The only layer noise is $E_1=\zeta F_1$, with centered $\zeta$ independent of $X,w$ and variance $v$. Before injection the background is zero.

Early injection with $B=I$ gives $Y=(1+\zeta)t/\sqrt2+\eta$. For arbitrary admissible $B$ let $p=\|u_w^\top B\|^2/2\le 1/2$. Then $c^2\le p$ and $K=(1+v)p+N$. The ratio is bounded by its value for $p=1/2$, attained for both words at $B=I$. Thus $G_{\rm early}=1/(1+v+2N)$.

After $F_1$, injection gives $Y=e^\top B X+\eta$. Averaging the two squared covariances gives $\|B^\top e\|^2/2$ by orthonormality of the two targets. Hence $G_{\rm late}=1/[2(1+N)]$, attained at $\|B^\top e\|=1$. Early injection wins exactly for $v<1$, ties at $v=1$ and loses for $v>1$. The decoder knows the full query in both cases.

## NF4 interpretation

A fixed rounded checkpoint has fixed weight errors, potentially biased and correlated across positions. For known quantized linear maps propagate their actual products. For a shared random quantization realization condition on it and average the joint moments appropriate to the decoder's information. For a nonlinear host the formulas are exact for the stated conditional linear channel and yield a local surrogate if the maps are Jacobians. A numerical Qwen site pair requires site-specific statistics or interventions.
