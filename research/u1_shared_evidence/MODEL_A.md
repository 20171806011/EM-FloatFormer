# Continuous phase alignment with one noisy reference

Write $G_b^A$ for the maximal expected cosine utility above its zero-cache value of zero. Each complex noise has independent real and imaginary parts of variance $1/2$. The initial phase and all local phases have independent normalized Haar priors. The query is independent of all signal variables. These conventions hold at every finite $m$.

## Posterior and sharing

Let $R_j=|Z_j|$, $\beta_j=\arg Z_j$, and define

$$
h_g(r)=\frac{I_1(2\sqrt g\,r)}{I_0(2\sqrt g\,r)},\qquad
d\rho_g(r)=2r e^{-r^2-g}I_0(2\sqrt g\,r)\,dr,\qquad
\mu_g=\int h_g\,d\rho_g,\quad \nu_g=\int h_g^2\,d\rho_g .
$$

Use any argument at the origin, an event of probability zero. For a Haar source phase $V$, the conditional density of $V$ given $Z=r e^{i\beta}$ is proportional to $\exp(2\sqrt g\,r\cos(v-\beta))$. Thus its posterior first moment is $h_g(r)e^{i\beta}$, and $R$ has law $\rho_g$.

Set $V_j=\Theta+\tau_j\Omega+\Phi_j$ modulo $2\pi$. Conditional translation of the independent Haar phases shows that $(V_j)_{j=1}^m$ is a product Haar vector independent of $(\Theta,\Omega)$. The joint observation likelihood in these coordinates factors over $\Theta,V_1,\ldots,V_m$, with $\Omega$ retaining its prior. Consequently, with $\chi(t)=\mathbb E e^{-it\Omega}$,

$$
q_j(Z)=\mathbb E[e^{i\Phi_j}\mid Z]
=h_{\gamma_0}(R_0)h_{\gamma_j}(R_j)e^{i(\beta_j-\beta_0)}\chi(\tau_j).
\tag{A1}
$$

The remainder through (A9) takes $\Omega=0$. Integrating the posterior pair moment gives, for $j\ne l$,

$$
\mathbb E[e^{i(\Phi_j-\Phi_l)}\mid Z]-q_j\overline q_l
=(1-h_{\gamma_0}(R_0)^2)h_{\gamma_j}(R_j)h_{\gamma_l}(R_l)e^{i(\beta_j-\beta_l)} .
\tag{A2}
$$

For positive finite payload SNRs this differs from zero almost surely. The raw de-rotated observations are also dependent. Their squared magnitudes have covariance $(1+2\gamma_0)(1+\gamma_j)(1+\gamma_l)>0$, since the independent Rice power variables share the multiplier $R_0^2$ and $\mathrm{Var}(R_0^2)=1+2\gamma_0$.

Nevertheless, in (A1) the marks $Y_j=h_{\gamma_j}(R_j)e^{i(\beta_j-\beta_0)}$ are independent isotropic complex variables independent of the entire pilot observation. Indeed, conditional on the pilot, translation by its angle preserves the product Haar law of the payload angles and leaves the independent payload magnitudes intact. The common reliability $h_{\gamma_0}(R_0)$ is a nonnegative multiplier on all posterior *scores*. This factorization is sufficient for cosine utility, despite the dependence in (A2).

## Finite budgets and decision boundaries

The full-information route takes the phase of $q_j$, giving

$$
G_\infty^A=\mu_{\gamma_0}\sum_j\pi_j\mu_{\gamma_j}.
\tag{A3}
$$

For $K=2^b$, let $u_{kj}$ be unit complex decoder actions. The exact finite codebook problem, in particular for $K=2,4$, is

$$
G_b^A=\mu_{\gamma_0}\max_{u\in(S^1)^{K\times m}}
  \mathbb E\max_{1\le k\le K}\sum_{j=1}^m\pi_j
       \operatorname{Re}(\overline{u}_{kj}Y_j).
\tag{A4}
$$

The expectation uses independent $R_j\sim\rho_{\gamma_j}$ and independent uniform angles. For a fixed codebook, sending the smallest maximizing row index is measurable and attains the pointwise upper bound for every encoder. Maximizing over the compact torus attains the displayed maximum by bounded convergence. Equivalently, on each positive-probability cell the optimal decoder phase is the argument of the conditional posterior moment. This handles possible ties, zero moments, and unused messages. In (A4) the boundary between two rows is the zero of their weighted score difference. Only the row index must survive the cache.

For one query, an exact finite-budget control is $G_b^A=\mu_{\gamma_0}\mu_{\gamma_1}(K/\pi)\sin(\pi/K)$. Order the $K$ codeword phases on the circle and write $d_k$ for their gaps, including the wrap-around gap. A gap contributes $2\sin(d_k/2)$ to the angular integral of the best cosine. The gaps sum to $2\pi$, so concavity of sine on $[0,\pi]$ gives the stated maximum, attained by uniform spacing.

For two codewords the expectation of the sum of their scores is zero. Using $\max(x,y)=(x+y+|x-y|)/2$, its variable part is
$\tfrac12\mathbb E|\sum_j\pi_j |u_{1j}-u_{2j}|\,h_{\gamma_j}(R_j)\cos U_j|$
with independent uniform $U_j$. Conditional on the other terms and the magnitude of one summand, its sign is fair. Its contribution to the conditional expectation has the form
$(|x+ct|+|x-ct|)/2=\max(|x|,c|t|)$ for $c\ge0$. Each coefficient can therefore be independently increased to 2. Antipodal codewords attain the optimum and

$$
G_1^A=\mu_{\gamma_0}\mathbb E\left|
  \sum_j\pi_j h_{\gamma_j}(R_j)\cos U_j\right|.
\tag{A5}
$$

The optimal decision compares *soft* projected posterior moments. To see the information lost by thresholding each projection to its sign, take two equal weights, equal positive payload SNRs, and opposite projected directions (angles near $0,\pi$). Exchanging two well-separated radii switches the optimal row while both local signs remain fixed. Both strict inequalities hold on open sets of positive density because $h_g$ rises continuously from zero to one for $g>0$ (its derivative in the concentration parameter is the variance of the cosine under the von Mises law). Even summing unnormalized I/Q projections can disagree. Set the first projected cosine to $1/2$, the second to $-1$, and fix the second radius so that its $h_g>1/2$. Increasing the first radius without bound makes the raw sum positive while the soft sum stays negative. Continuity again gives positive-probability neighborhoods.

## Exact fixed-budget limits at equal weights and SNRs

Put $\pi_j=1/m,\ \gamma_j=\gamma$, and $v=\nu_\gamma/2$. When $v=0$, both limits below vanish. Otherwise, for each sequence of deterministic codebooks with fixed $K$, define standardized row scores

$$
X_{mk}=\frac{1}{\sqrt{mv}}\sum_{j=1}^m
  \operatorname{Re}(\overline u_{kj}Y_j),\qquad
C_{m,kl}=\mathbb E X_{mk}X_{ml}
=\frac1m\sum_{j=1}^m\operatorname{Re}(\overline u_{kj}u_{lj}).
\tag{A6}
$$

On every subsequence with $C_m\to C$, the bounded independent vector triangular array satisfies the Lindeberg condition. Applying the scalar central limit theorem to each linear combination gives $X_m\Rightarrow N(0,C)$, also when $C$ is singular (zero limiting variance implies convergence in probability). The maxima are uniformly integrable since $\mathbb E\max_k|X_{mk}|^2\le K$. Thus their expectations converge. The correlation matrices are compact, so this argument applies to maximizing codebooks along any subsequence attaining their limit superior.

The ordinary scalar CLT in (A5) gives the first exact limit,

$$
\boxed{\lim_{m\to\infty}m(G_1^A)^2=\mu_{\gamma_0}^2\,\nu_\gamma/\pi.}
\tag{A7}
$$

For $K=4$, Sun, Hu and Lan proved that the expected maximum of four centered unit-variance Gaussian variables is maximized when each off-diagonal correlation is $-1/3$. This theorem supplies an upper bound for *every* limiting covariance in (A6). It is attained by cycling three four-entry columns of real unit phasors

$$
(+,+,-,-),\qquad (+,-,+,-),\qquad (+,-,-,+).
$$

Here $+$ and $-$ denote the admissible decoder actions $1$ and $-1$. Each distinct pair agrees once per three columns, giving limiting correlation $-1/3$ including for lengths not divisible by three. The continuous source and its Gaussian observation law are used throughout this construction. The finite-$m$ optimum is still (A4).

For independent standard normal $H_1,\ldots,H_4$, the equicorrelated limiting vector has coordinates $\sqrt{4/3}(H_k-\overline H)$. Write $\phi,\Psi$ for the standard normal density and CDF. Integration by parts gives

$$
L_4=\mathbb E\max_k H_k=4\int x\phi(x)\Psi(x)^3\,dx
=12\int\phi(x)^2\Psi(x)^2\,dx
=\frac{3}{2\sqrt\pi}\left(1+\frac{2}{\pi}\arcsin\frac13\right).
\tag{A8}
$$

In the last step, normalize $\phi^2$ to the $N(0,1/2)$ density. For an independent $X$ with this density, $\mathbb E\Psi(X)^2$ is the positive-quadrant probability of $(X-H_1,X-H_2)$, whose correlation is $1/3$. Rotational symmetry of two independent standard normals gives this probability as $1/4+\arcsin(1/3)/(2\pi)$.

$$
\boxed{\lim_{m\to\infty}m(G_2^A)^2
=\mu_{\gamma_0}^2\frac{\nu_\gamma}{2}\frac43 L_4^2.}
\tag{A9}
$$

The common pilot enters both constants through the square of its *mean* reliability, since its positive amplitude factors out of the expectation in (A4).

Gaussian extremum reference: Wei Sun, Ze-Chun Hu and Guolie Lan, *The 4-D Gaussian Random Vector Maximum Conjecture and the 3-D Simplex Mean Width Conjecture*, 2020. [arXiv:2008.04827](https://arxiv.org/abs/2008.04827)
