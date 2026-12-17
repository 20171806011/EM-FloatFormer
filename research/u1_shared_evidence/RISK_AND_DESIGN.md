# Timing criteria and a finite-energy comparison

Write $W=\omega_{\max}$, $t_1$ for the first pilot time, $x_j=\tau_j-t_1$, and $E=\sum_l\Gamma_l$. [CFO.md](CFO.md) gives the exact noiseless-alias floor and the finite-energy coherent oracle ceiling. The following tightens the interval weight in the two-world comparison and gives two explicit timing objectives.

## Pair all possible disjoint neighbors at a fixed shift

Fix $0<h<2W$, put $A=2W/h=N+s$, $N=\lfloor A\rfloor$, $0\le s<1$, and define

$$
\eta(h)=\frac{2[(1-s)\lfloor N/2\rfloor+s\lfloor(N+1)/2\rfloor]}{A},\qquad
D(h)^2=4\sum_l\Gamma_l\sin^2\!\frac{h(t_l-t_1)}2 .
$$

Partition the uniform CFO interval into arithmetic chains of step $h$, indexed by the residue of $\Omega+W$ modulo $h$. Up to null endpoints a chain contains $N$ or $N+1$ points, on fractions $1-s$ and $s$ of a residue interval. Pair consecutive points in each chain, starting at its smallest member. A chain of length $n$ admits exactly $\lfloor n/2\rfloor$ disjoint pairs. Dividing the prior mass of all paired points by the full interval length gives $\eta(h)$, the greatest coverage by disjoint pairs separated by $h$.

Shift $\Theta$ by $-ht_1$ and each active payload phase by $-hx_i$ across a pair. All payload means and the first pilot mean agree; the two complex Gaussian pilot means are separated by $D(h)$. The modulus of each component of that difference depends only on its time and energy. Reveal the unordered pair of full states on matched points and the exact state elsewhere. The prior weights in the pair are equal by translation invariance. The two-hypothesis probability of error is $e_h=\Phi_{\rm N}(-D(h)/\sqrt2)$, from the Gaussian midpoint test with real noise variance $1/2$. At posterior branch weights $p,1-p$, the best cosine score is $|p+(1-p)e^{ihx_j}|$. Convexity on the two half intervals in $p$ gives
$1-|p+(1-p)e^{ihx_j}|\ge 2\min(p,1-p)(1-|\cos(hx_j/2)|)$. Hence in Model A,

$$
1-\mathbb E U_j\ \ge\ \eta(h)\,2 e_h[1-|\cos(hx_j/2)|].
$$

For B this construction is admissible when $hx_i\in\pi\mathbb Z$ for every active payload. If $hx_j\in\pi(2\mathbb Z+1)$, the correct signs disagree and
$P_{{\rm wrong},j}\ge\eta(h)e_h$. Multiplying by $\delta_j$ gives the excess final BER over $p_{g,j}$. Inactive non-target signs can be left unchanged. Take the supremum over admissible shifts. The exact floor for identical noiseless alias fibers uses every branch at once and is given in CFO.md.

## A positive constant in growing dimension needs cache bits

With equal question weights, give the encoder all true private states. For any fixed decoder row its score is an average of independent centered summands. In A, $\mathbb E e^{s\cos U}=I_0(s)\le e^{s^2/4}$ by the series. In B use $\cosh s\le e^{s^2/2}$ in sign-correlation units. Bounding the exponential moment of the maximum by the sum over the $2^b$ rows, applying Jensen and minimizing over $s>0$ gives

$$
G_b^A\le\sqrt{b\ln(2)/m},\qquad
G_b^B\le(\delta/2)\sqrt{2b\ln(2)/m}.
$$

The B inequality uses equal BER gaps. A minimum per-question gain cannot exceed its average. Thus no number of pilots suffices for a fixed positive gain margin uniform in growing $m$ at a fixed bit budget.

## Distinct timing objectives

For strict positivity, every geometry passing the coset tests in CFO.md achieves the specified objective. For actual expected gain, a one-question example is informative. A single movable pilot of energy $E$ at $t$, a target at $\tau$ with SNR $g$, and $K=2^b$ give

$$
G_b^A(t)=\mu_E\mu_g|\operatorname{sinc}(W(\tau-t))|\frac{K}{\pi}\sin(\pi/K).
$$

When $W,E,g>0$, $b\ge1$, and $t=\tau$ is admissible, its unique maximum is at $\tau$. Changing the target therefore changes the optimal time while leaving the SNRs and feasible interval fixed. The general posterior-codebook value can be optimized over the allowed times and energy splits once a quantitative design objective is specified.

For the separate objective of local estimation of CFO from the pilots with unknown intercept phase, the Schur-complement Fisher information is

$$
\mathcal I_{\Omega\mid\Theta}
=2\sum_l\Gamma_l(t_l-\bar t)^2,\qquad
\bar t=E^{-1}\sum_l\Gamma_l t_l .
$$

This follows from differentiating the complex Gaussian mean, with Fisher inner product $2\operatorname{Re}\langle\cdot,\cdot\rangle$. In $[0,T]$ the weighted variance is at most $T^2/4$ by $t^2\le Tt$, so $\mathcal I\le ET^2/2$. Half of the energy at each endpoint attains equality. When $WT>\pi$ this locally optimal two-endpoint design admits exact CFO aliases. A third noncommensurate time, or a rational time of sufficiently large denominator, can remove those exact aliases at the stated CFO prior width. The finite-energy inequalities above still apply.
