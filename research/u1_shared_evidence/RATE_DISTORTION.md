# Linear-rate routing at zero frequency offset

Let the questions have equal prior, let every business window have the same SNR
$\gamma>0$, and fix pilot SNR $\gamma_0>0$. Write $R=\alpha\log 2$
in nats per question, with $b_m/m\to\alpha$. All logarithms in this note
are natural. The binary states are independent fair signs. Model A gain
is expected cosine utility. Model B gain is the reduction in BER relative
to a fair window choice. For a common gap $\delta=p_b-p_g$, this is
$\delta/2$ times the expected product of the chosen and correct signs.
For either game a cache of $b_m$ bits specifies one member of a fixed
codebook of at most $2^{b_m}$ action words.

## Exact envelopes

Write $A(t)=I_1(t)/I_0(t)$. Let $Y_g$ have density
$2y\exp(-y^2-g)I_0(2\sqrt g\,y)$ on $y>0$, and define
$S_g=A(2\sqrt g\,Y_g)$.

**Model A.** Define $L_A(\lambda)=\mathbb E\log I_0(\lambda S_\gamma)$.
The asymptotic optimal gain is

$$
G_A^*(\alpha)=\mathbb E S_{\gamma_0}\, L_A'(\lambda_A),
\qquad R=\lambda_A L_A'(\lambda_A)-L_A(\lambda_A),
\qquad L_A'(\lambda)=\mathbb E[S_\gamma A(\lambda S_\gamma)] .
$$

**Model B.** Let $P_\gamma=\sqrt\gamma\,\xi+N$, where $\xi$ is a
fair sign and $N\sim N(0,1/2)$ is independent. Set
$D_\gamma=\tanh(2\sqrt\gamma\,P_\gamma)$ and
$L_B(\lambda)=\mathbb E\log\cosh(\lambda D_\gamma)$. The asymptotic
optimal BER gain is

$$
G_B^*(\alpha)=\frac{\delta}{2}\operatorname{erf}(\sqrt{\gamma_0})\,L_B'(\lambda_B),
\qquad R=\lambda_B L_B'(\lambda_B)-L_B(\lambda_B),
\qquad L_B'(\lambda)=\mathbb E[D_\gamma\tanh(\lambda D_\gamma)].
$$

Each $\lambda$ is unique for $0<\alpha<1$. These are one-dimensional
expectations under the stated Gaussian noise convention. A zero business
or pilot SNR gives zero gain in both games by independence or global
rotation/sign symmetry. The coding formulas below also identify the
full-information endpoints, $\mathbb E S_{\gamma_0}\mathbb E S_\gamma$
for Model A and $(\delta/2)\operatorname{erf}(\sqrt{\gamma_0})
\operatorname{erf}(\sqrt\gamma)$ for the many-window limit in Model B.

## Model A reduces exactly at every blocklength

The angles $T_0=\Theta$ and $T_j=\Theta+\Phi_j\bmod 2\pi$ are
independent Haar angles. Their posterior laws given the observations
factor, with first moments $A(2\sqrt{\gamma_j}|Z_j|)e^{i\arg Z_j}$.
Thus $\mathbb E[e^{i\Phi_j}\mid Z]=S_0 X_j$, where
$S_0=A(2\sqrt{\gamma_0}|Z_0|)$ and
$X_j=A(2\sqrt\gamma|Z_j|)e^{i(\arg Z_j-\arg Z_0)}$.
Conditional on any $Z_0$, the $X_j$ are iid isotropic and have a law
independent of $Z_0$. For a fixed action codebook, maximizing the sum
of posterior utilities uses the word maximizing
$\sum_j\mathrm{Re}(X_j\bar a_j)$. Its expected reward consequently
factors into $\mathbb E S_0$ times the iid coding reward. This step
integrates the uncertainty of the pilot phase even when $b_m$ is finite.

## Model B reduces asymptotically with a physical encoder

First give the encoder the unoriented line $e^{2i\Theta}$. Choose
$\theta\in[0,\pi)$ on that line and let $H=e^{i(\Theta-\theta)}$ be
the residual fair sign. Conditional on the line, the signs $H$ and
$(H e^{i\Phi_j})_{j=1}^m$ are independent fair signs. Project the
observations on $e^{i\theta}$. The pilot projection has the real
binary Gaussian channel law with SNR $\gamma_0$, and the projected
business windows have independent laws $P_\gamma$. The orthogonal
components are independent Gaussian noise. Write

$$
q=\tanh(2\sqrt{\gamma_0}\,\mathrm{Re}(Z_0 e^{-i\theta})),\qquad
D_j=\tanh(2\sqrt\gamma\,\mathrm{Re}(Z_j e^{-i\theta})).
$$

The genie posterior for the $j$-th sign is $qD_j$. Set
$X_j=\operatorname{sign}(q)D_j$. Conditional on the line and the pilot
the $X_j$ are iid and have the symmetric law $D_\gamma$. Their joint
law is independent of $|q|$. For every fixed codebook the genie gain
therefore factors into the iid coding gain multiplied by
$(\delta/2)\mathbb E|q|$. A scalar pilot has optimal sign decision
$\operatorname{sign}\mathrm{Re}(Z_0e^{-i\theta})$, whence

$$
\mathbb E|q|=1-2Q(\sqrt{2\gamma_0})=\operatorname{erf}(\sqrt{\gamma_0}).
$$

To attain this upper bound with the actual observations, use
$\widehat\theta=\frac12\arg\sum_j Z_j^2\pmod\pi$, and compute
$\widehat X_j$ with $\widehat\theta$ in both the pilot and business
projections. Conditional on $\Theta$, the empirical mean of $Z_j^2$
converges almost surely to $\gamma e^{2i\Theta}$, since the circular
noise has zero second complex moment. The oriented vector
$\operatorname{sign}(\mathrm{Re}(Z_0e^{-i\widehat\theta}))
e^{i\widehat\theta}$ converges almost surely to its true-line version.
The sign is unambiguous almost surely, and the oriented vector does
not depend on the representative of the line. Since $\tanh$ is
1-Lipschitz, the empirical mean of $|\widehat X_j-X_j|$ is bounded by
$2\sqrt\gamma$ times the error between the oriented vectors times the
empirical mean of $|Z_j|$. The latter converges to a finite value.
Since each summand is at most 2, the expected mean error also tends
to zero.

For any fixed codebook, a maximizer on $\widehat X$ loses at most
$2m^{-1}\sum_j|\widehat X_j-X_j|$ in the normalized score evaluated
on $X$. Multiplication by $|q|\le1$ preserves the bound. Conditioning
on the genie observations evaluates the true risk of this physical
encoder because its selected word is a function of $Z$. The bound holds
for every codebook size and hence for $2^{\lfloor\alpha m\rfloor}$
words. The decoder only receives the cache index and the question.

## Coding proof for the two iid sources

Let $s=|X|$. The phase of $X$ given $s$ has the Haar law on the
circle (A) or the two signs (B). Write $v(x,a)=\mathrm{Re}(x\bar a)$
in A and $v(x,a)=xa$ in B, and let $H(da)$ be uniform on the action
space. The quantity

$$
Z_\lambda(s)=\int e^{\lambda v(x,a)}H(da)
=\begin{cases} I_0(\lambda s)&\text{A},\\
                 \cosh(\lambda s)&\text{B}\end{cases}
$$

also equals the conditional moment generating function for a random
source phase at any fixed action. Put $L(\lambda)=\mathbb E\log
Z_\lambda(s)$.

**Converse.** Conditional on the magnitudes $s_1,\ldots,s_m$, each
fixed word has exponential score moment $\prod_jZ_\lambda(s_j)$.
Bounding the exponential of the maximum by the sum over the $M$
words and applying Jensen gives, for $\lambda>0$,

$$
\frac1m\mathbb E\max_{a\in C}\sum_jv(X_j,a_j)
\ \le\ \frac{(\log M)/m+L(\lambda)}{\lambda}.
$$

**Achievability.** For a fixed source word, tilt uniform actions
independently using
$$
K_\lambda(da\mid x)=
e^{\lambda v(x,a)-\log Z_\lambda(|x|)}H(da).
$$
The one-letter mean score is $L'(\lambda)$ after source averaging.
The conditional log density ratio against Haar has mean
$R_\lambda=\lambda L'(\lambda)-L(\lambda)$ after that same averaging.
For typical iid source words, the conditional means of the two empirical
averages converge to these quantities by the law of large numbers.
For fixed $\lambda$, both summands are bounded; under the product tilt,
their empirical averages are within $\epsilon$ of these limits with
probability tending to one. Changing measure to product Haar shows that a
uniform codeword has score at least $m(L'(\lambda)-\epsilon)$ with
probability at least $(1-o(1))e^{-m(R_\lambda+\epsilon)}$ on typical
source words. Choose $M=2^{b_m}$ independent uniform words. If
$R_\lambda+\epsilon<R$, the probability of missing every qualifying
word tends to zero. Bounded utility gives the same conclusion in
expectation; some deterministic codebook attains at least this ensemble
mean. Send $\epsilon\downarrow0$ and $R_\lambda\uparrow R$.

The envelope is therefore $\inf_{\lambda>0}(R+L(\lambda))/\lambda$.
For a nondegenerate source $R_\lambda$ increases strictly from zero,
since $R_\lambda'=\lambda L''(\lambda)>0$ and the second derivative
is the averaged positive conditional variance under the tilt. In B
$R_\lambda\uparrow\log2$ because $s>0$ almost surely and the
binary tilt concentrates on the correct sign. In A,
$tA(t)-\log I_0(t)=\tfrac12\log(2\pi t)-\tfrac12+o(1)$ as
$t\to\infty$; this function increases from zero. Since $s>0$
almost surely, monotone convergence gives $R_\lambda\uparrow\infty$.
The claimed derivatives give the minimizing values for the requested
range of rates.

## Unequal binary BER gaps

If symmetry refers only to the priors and SNRs, the BER gain also
depends on the gaps. Write $c_j=\delta_j/2$. When the empirical law
of the bounded $c_j$ converges to a law $\mu$, the formula becomes

$$
G_B^*(\alpha)=\operatorname{erf}(\sqrt{\gamma_0})\,
\inf_{\lambda>0}\frac{R+
\int\mathbb E\log\cosh(\lambda c D_\gamma)\,\mu(dc)}{\lambda}.
$$

Apply the same proof to the scores $c_jX_ja_j$. The conditional means
in the coding proof converge in probability by independence, bounded
variance and convergence of the empirical gap law. If a limiting
fraction of the weights vanishes, the infimum includes saturation at the
full gain when $R\ge(1-\mu(\{0\}))\log2$, as follows by taking
$\lambda\to\infty$. With unspecified gap sequences, the two SNRs
alone do not determine a limiting BER gain.
