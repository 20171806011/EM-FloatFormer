# Continuation: 02_capsule2_u1_discretization

> **Model**: `gpt-6.3-astra` | **Effort**: `medium` | **Prev**: `resp_013fe2c34460e09f006b365a26cad887d2920e4b9fcdc29628` | **Resp**: `resp_013fe2c34460e09f006b3661305ce087d28245a69a3e9ba2aa` | **Status**: `completed` | **Elapsed**: `507.11s` | **Usage**: `{"input_tokens": 3819, "input_tokens_details": {"cache_write_tokens": 3816, "cache_write_tokens_details": {"ttl_12h_tokens": 0, "ttl_30m_tokens": 3816}, "cached_tokens": 0}, "output_tokens": 33770, "output_tokens_details": {"reasoning_tokens": 197}, "total_tokens": 37589}`

---

# Attack Capsule 2 — Mathematical Report
## Continuous \(U(1)\) quotient geometry, finite-alphabet quantization, Haar discretization, and the Theory B gap

## Executive conclusions

There are two sharp mathematical results available here, together with two necessary corrections to the proposed statements. The continuous-to-discrete greedy-ratio problem requires a separate treatment.

| Target | Conclusion | Status |
|---|---|---|
| Lemma 2.1: circular Voronoi floor | \(1-\rho_{\mathrm{AWGN}}\operatorname{sinc}(\pi/2^b)\) | **Sharp under the appropriate posterior rotational-symmetry hypothesis** |
| Lemma 2.1: excess quantization floor | \(\rho_{\mathrm{AWGN}}\frac{\pi^2}{6}2^{-2b}+O(\rho_{\mathrm{AWGN}}2^{-4b})\) | **Proved** |
| Lemma 2.1: bit-independent axis drift | False without normalization or a nondegenerate orbit-amplitude hypothesis | **Counterexample and corrected theorem** |
| Lemma 2.2(1): Haar transfer | \(\displaystyle \frac{\pi^2}{8}\frac{L_{\mathrm{lip}}}{M^2}\) | **Proved with optimal constant** |
| Lemma 2.2(1): Fourier formulation | Requires both positive and negative frequencies | **Corrected and proved** |
| Lemma 2.2(2): seven-line obstruction | Failure of exact algebraic approximation does not by itself imply a greedy-ratio gap | **Logical implication ruled out** |
| Lemma 2.2(2): weak approximation | Weak approximation alone does not preserve adversarial greedy ties, even for bounded likelihood ratios | **Explicit witness below** |
| Lemma 2.2(2): unconditional \(R_c=R_{\mathrm{greedy}}\) or strict inequality | Not established from the supplied definitions and theorem summaries | **Open in this report** |

The most important new quantitative conclusion is the sharp Haar constant:

\[
\boxed{
\sup_{u,\theta}
\left\|
(\Pi_{C_M}-\Pi_{U(1)})F(u;\theta)
\right\|_\infty
\le
\frac{\pi^2}{8M^2}L_{\mathrm{lip}}.
}
\]

The most important structural conclusion for Theory B is that the relevant approximation problem is not simply approximation of likelihood measures. It is approximation of likelihood measures **together with their greedy decision correspondences**.

---

# Part I. Target Lemma 2.1 — Sharp circular quantization floor

## 1.1. Necessary distinction between carrier symmetry and payload symmetry

Write

\[
N=2^{b_{\mathrm{bits}}},\qquad
\varepsilon_N=\frac{\pi}{N},
\qquad
\operatorname{sinc}(x)=
\begin{cases}
\sin(x)/x,&x\ne0,\\
1,&x=0.
\end{cases}
\]

We identify \(S^1\) with the complex unit circle.

Let the target phase be

\[
T=e^{i\Phi},
\]

and let \(Z\in\mathbb C^{M_{\mathrm{dim}}}\) be the observation.

For a unit-modulus estimate \(D\), the loss is

\[
\ell(D,T)=1-\operatorname{Re}(\overline DT)
=1-\cos(\widehat\Phi-\Phi).
\]

There is an important distinction:

- Uniform global carrier phase means
  \[
  Z\overset d=e^{i\theta}Z.
  \]
- Uniform relative payload phase means
  \[
  T\overset d=e^{i\alpha}T.
  \]

The former does not imply the latter.

### Counterexample 1: constant relative phase

Take

\[
Z=(e^{i\Theta},e^{i\Theta}),
\qquad
\Theta\sim\operatorname{Unif}[0,2\pi).
\]

Then \(Z\) is globally rotation-invariant, but

\[
T=\frac{Z_1\overline{Z_2}}{|Z_1\overline{Z_2}|}=1
\]

almost surely.

The constant encoder and constant decoder \(D=1\) achieve zero loss for every bit budget.

At \(\nu_e=0\), the proposed universal lower bound is

\[
1-\operatorname{sinc}(\pi/N)>0,
\]

which is a contradiction.

### Counterexample 2: finite payload alphabet

Suppose the relative payload belongs to \(C_4\), uniformly, and the observation is noiseless:

\[
Z=(e^{i\Theta}T,e^{i\Theta}),
\qquad T\in C_4.
\]

For \(b_{\mathrm{bits}}\ge2\),

\[
T=Z_1\overline{Z_2}
\]

can be encoded exactly using four labels.

The optimal loss is again zero.

Consequently, the continuous Voronoi floor cannot hold unchanged for a finite relative-phase alphabet.

The correct theorem requires a symmetry condition on the phase being estimated, or, more generally, on its posterior first moment.

---

## 1.2. Posterior first-moment formulation

Define

\[
A(Z)=\mathbb E[T\mid Z].
\]

Since \(|T|=1\),

\[
|A(Z)|\le1
\]

almost surely.

Write

\[
A(Z)=R(Z)e^{i\Psi(Z)},
\qquad
0\le R(Z)\le1,
\]

with arbitrary measurable choice of \(\Psi\) when \(R=0\).

Define

\[
\rho=\mathbb E[R].
\]

For any measurable estimate \(D(Z)\in S^1\),

\[
\begin{aligned}
\mathbb E[\ell(D,T)]
&=1-\mathbb E[\operatorname{Re}(\overline DT)]\\
&=1-\mathbb E[
  \operatorname{Re}(\overline D\mathbb E[T\mid Z])
].
\end{aligned}
\]

Therefore

\[
\boxed{
\mathbb E[\ell(D,T)]
=
1-\mathbb E[R\cos(\widehat\Phi-\Psi)].
}
\]

The optimal unquantized decoder is

\[
D_*(Z)=\frac{A(Z)}{|A(Z)|}
\]

whenever \(A(Z)\ne0\).

Thus

\[
\boxed{
\inf_{D:\mathsf Z\to S^1}
\mathbb E[\ell(D,T)]
=1-\rho.
}
\]

This identifies the appropriate meaning of the proposed AWGN coefficient:

\[
\boxed{
\rho_{\mathrm{AWGN}}
=
\mathbb E\left[
\left|\mathbb E[e^{i\Phi}\mid Z]\right|
\right].
}
\]

In general, this coefficient can depend on the full observation model, not merely on \(\nu_e\).

---

## 1.3. Exact symmetry hypothesis

The required condition is the weighted Haar identity

\[
\boxed{
\mathbb E[R\,h(\Psi)]
=
\frac{\rho}{2\pi}
\int_0^{2\pi}h(t)\,dt
}
\tag{H}
\]

for every bounded measurable \(2\pi\)-periodic \(h\).

Condition (H) is slightly weaker than requiring \(\Psi\) to be uniform and independent of \(R\).

A sufficient condition is circular symmetry of the posterior moment:

\[
A\overset d=e^{i\alpha}A
\qquad
\text{for every }\alpha.
\]

### Proof of sufficiency

For bounded measurable \(h\),

\[
\mathbb E[R h(\Psi)]
=
\mathbb E[R h(\Psi+\alpha)]
\]

for every \(\alpha\).

Integrating over \(\alpha\) gives

\[
\begin{aligned}
\mathbb E[R h(\Psi)]
&=
\frac1{2\pi}
\int_0^{2\pi}
\mathbb E[R h(\Psi+\alpha)]\,d\alpha\\
&=
\mathbb E\left[
R\frac1{2\pi}
\int_0^{2\pi}h(\Psi+\alpha)\,d\alpha
\right]\\
&=
\mathbb E[R]\frac1{2\pi}
\int_0^{2\pi}h(t)\,dt.
\end{aligned}
\]

This is (H). \(\square\)

---

# 2. Sharp circular isoperimetric inequality

## Theorem 2.1A — One-cell circular rearrangement

Let \(E\subseteq S^1\) be measurable with angular Lebesgue measure

\[
|E|=a,\qquad 0\le a\le2\pi.
\]

Then for every decoder angle \(\alpha\),

\[
\boxed{
\int_E\cos(t-\alpha)\,dt
\le
2\sin(a/2).
}
\]

Equality is attained by a centered arc of length \(a\).

### Proof

By rotation, it is enough to take \(\alpha=0\).

Represent the circle by \([-\pi,\pi)\), and let

\[
I=[-a/2,a/2].
\]

Because \(|I|=|E|\),

\[
|I\setminus E|=|E\setminus I|.
\]

For \(t\in I\),

\[
\cos t\ge\cos(a/2),
\]

whereas for \(t\notin I\),

\[
\cos t\le\cos(a/2).
\]

Hence

\[
\begin{aligned}
\int_I\cos t\,dt-\int_E\cos t\,dt
&=
\int_{I\setminus E}\cos t\,dt
-
\int_{E\setminus I}\cos t\,dt\\
&\ge
\cos(a/2)
\bigl(|I\setminus E|-|E\setminus I|\bigr)\\
&=0.
\end{aligned}
\]

Finally,

\[
\int_I\cos t\,dt
=
\int_{-a/2}^{a/2}\cos t\,dt
=
2\sin(a/2).
\]

This proves the claim. \(\square\)

The proof does not assume that the original encoder cells are connected.

---

## Theorem 2.1B — Sharp \(N\)-point circle quantization

For arbitrary decoder angles

\[
\alpha_1,\ldots,\alpha_N,
\]

one has

\[
\boxed{
\frac1{2\pi}
\int_0^{2\pi}
\max_{1\le j\le N}\cos(t-\alpha_j)\,dt
\le
\frac{N}{\pi}\sin\frac{\pi}{N}.
}
\]

Equivalently,

\[
\boxed{
\frac1{2\pi}
\int_0^{2\pi}
\max_j\cos(t-\alpha_j)\,dt
\le
\operatorname{sinc}(\pi/N).
}
\]

The constant is optimal.

### Proof

Choose a measurable nearest-codepoint partition

\[
S^1=E_1\sqcup\cdots\sqcup E_N,
\]

breaking ties deterministically.

Let

\[
a_j=|E_j|.
\]

Then

\[
a_j\ge0,\qquad
\sum_{j=1}^N a_j=2\pi.
\]

By Theorem 2.1A,

\[
\begin{aligned}
\int_0^{2\pi}
\max_j\cos(t-\alpha_j)\,dt
&=
\sum_{j=1}^N
\int_{E_j}\cos(t-\alpha_j)\,dt\\
&\le
2\sum_{j=1}^N\sin(a_j/2).
\end{aligned}
\]

The function \(\sin x\) is concave on \([0,\pi]\), so Jensen's inequality gives

\[
\frac1N\sum_{j=1}^N\sin(a_j/2)
\le
\sin\left(\frac1{2N}\sum_j a_j\right)
=
\sin(\pi/N).
\]

Consequently,

\[
\frac1{2\pi}
\int_0^{2\pi}
\max_j\cos(t-\alpha_j)\,dt
\le
\frac N\pi\sin(\pi/N).
\]

For equality choose

\[
\alpha_j=\frac{2\pi j}{N},
\qquad j=0,\ldots,N-1.
\]

The Voronoi cells have equal angular width \(2\pi/N\), and every cell is a centered arc.

Therefore both inequalities are equalities. \(\square\)

---

# 3. Exact AWGN-plus-quantization theorem

## Theorem 2.1C — Sharp posterior-weighted quantization floor

Let \(T\in S^1\), let \(Z\) be an observation, and let

\[
A(Z)=\mathbb E[T\mid Z]=Re^{i\Psi}.
\]

Suppose condition (H) holds, and let

\[
\rho=\mathbb E[R].
\]

Then for every deterministic measurable encoder

\[
\mathrm{Enc}:\mathsf Z\to[N]
\]

and decoder

\[
\mathrm{Dec}:[N]\to S^1,
\]

one has

\[
\boxed{
\mathbb E[1-\cos(\widehat\Phi-\Phi)]
\ge
1-\rho\operatorname{sinc}(\pi/N).
}
\]

Moreover, equality is attainable.

### Proof

Write

\[
\mathrm{Dec}(j)=e^{i\alpha_j}.
\]

Conditioning on \(Z\),

\[
\mathbb E[\cos(\widehat\Phi-\Phi)]
=
\mathbb E[
R\cos(\alpha_{\mathrm{Enc}(Z)}-\Psi)
].
\]

Pointwise,

\[
R\cos(\alpha_{\mathrm{Enc}(Z)}-\Psi)
\le
R\max_j\cos(\Psi-\alpha_j).
\]

Using condition (H),

\[
\begin{aligned}
\mathbb E[\cos(\widehat\Phi-\Phi)]
&\le
\frac{\rho}{2\pi}
\int_0^{2\pi}
\max_j\cos(t-\alpha_j)\,dt\\
&\le
\rho\operatorname{sinc}(\pi/N).
\end{aligned}
\]

Subtracting from one proves the lower bound.

To attain equality, use equally spaced decoder phases

\[
\alpha_j=\frac{2\pi j}{N},
\]

and encode the nearest sector to

\[
\Psi(Z)=\arg\mathbb E[T\mid Z].
\]

The pointwise maximization and the circular isoperimetric bound are then both exact. \(\square\)

---

## Corollary 2.1D — Quotient-invariant encoder

Suppose in addition that

\[
A(e^{i\theta}Z)=A(Z).
\]

Then the optimal nearest-sector encoder can be chosen \(U(1)\)-invariant.

Indeed,

\[
\Psi(e^{i\theta}Z)=\Psi(Z)
\]

wherever \(A\ne0\), and the zero-posterior-moment set can use an invariant constant label.

Thus the optimum over invariant encoders equals the unrestricted optimum:

\[
\boxed{
\inf_{\substack{\mathrm{Enc},\mathrm{Dec}\\
\mathrm{Enc}\ U(1)\text{-invariant}}}
\mathbb E[\ell]
=
1-\rho\operatorname{sinc}(\pi/N).
}
\]

This supplies the desired connection to quotient factorization.

The relevant symmetry structure is:

1. Global carrier rotation leaves the target posterior moment invariant.
2. Relative payload rotation acts equivariantly on that posterior moment.
3. Relative payload symmetry induces the weighted Haar identity.

These are different symmetry statements and should be separate hypotheses in the formal development.

---

# 4. Explicit circular AWGN models

## 4.1. Single-phase circular AWGN

Consider

\[
T=e^{i\Phi},\qquad
\Phi\sim\operatorname{Unif}[0,2\pi),
\]

and

\[
Y=T+W,
\qquad
W\sim\mathcal{CN}(0,\nu_e),
\]

where

\[
p_W(w)=\frac1{\pi\nu_e}e^{-|w|^2/\nu_e}.
\]

For \(\nu_e>0\), write

\[
Y=re^{i\psi}.
\]

The posterior density is

\[
p(\phi\mid Y=y)
\propto
\exp\left(
\frac{2r}{\nu_e}\cos(\phi-\psi)
\right).
\]

Define

\[
I_n(x)
=
\frac1{2\pi}
\int_0^{2\pi}
e^{x\cos t}\cos(nt)\,dt.
\]

Then

\[
\boxed{
\mathbb E[T\mid Y=y]
=
e^{i\psi}
\frac{I_1(2r/\nu_e)}{I_0(2r/\nu_e)}.
}
\]

The radial density is

\[
p_{|Y|}(r)
=
\frac{2r}{\nu_e}
e^{-(r^2+1)/\nu_e}
I_0(2r/\nu_e).
\]

Consequently,

\[
\boxed{
\rho_1(\nu_e)
=
\frac2{\nu_e}
\int_0^\infty
r e^{-(r^2+1)/\nu_e}
I_1(2r/\nu_e)\,dr.
}
\]

At zero noise,

\[
\rho_1(0)=1.
\]

Circular covariance establishes condition (H), so the optimal \(N\)-label risk is exactly

\[
1-\rho_1(\nu_e)\operatorname{sinc}(\pi/N).
\]

---

## 4.2. Two independent noisy phases and relative-phase recovery

Consider

\[
Y_j=e^{i\Phi_j}+W_j,
\qquad j=1,2,
\]

where the phases are independent Haar-uniform and the noises are independent circular complex Gaussians with variance \(\nu_e\).

Take the relative target

\[
T=e^{i(\Phi_1-\Phi_2)}.
\]

Conditional independence gives

\[
\mathbb E[T\mid Y_1,Y_2]
=
\mathbb E[e^{i\Phi_1}\mid Y_1]\,
\overline{\mathbb E[e^{i\Phi_2}\mid Y_2]}.
\]

Therefore

\[
\Psi=\arg Y_1-\arg Y_2
\]

and

\[
R=
\frac{I_1(2|Y_1|/\nu_e)}{I_0(2|Y_1|/\nu_e)}
\frac{I_1(2|Y_2|/\nu_e)}{I_0(2|Y_2|/\nu_e)}.
\]

In particular,

\[
\boxed{
\rho_{\mathrm{rel}}(\nu_e)=\rho_1(\nu_e)^2.
}
\]

The posterior moment is invariant under simultaneous carrier rotation:

\[
(Y_1,Y_2)\longmapsto(e^{i\theta}Y_1,e^{i\theta}Y_2).
\]

The relative phase is Haar-uniform, and the optimal risk is

\[
\boxed{
\mathcal E_b^*
=
1-\rho_1(\nu_e)^2
\operatorname{sinc}\left(\frac{\pi}{2^b}\right).
}
\]

This is a concrete model satisfying the intended Target Lemma 2.1 exactly.

Unknown CFO, phase diffusion, unequal amplitudes, and I/Q imbalance require separate verification of the posterior symmetry. The formula is not automatically preserved merely because the channel includes circular AWGN.

---

# 5. Sharp excess quantization constants

Let

\[
x=\frac{\pi}{2^b},
\qquad b\ge1.
\]

Since \(0<x\le\pi/2\),

\[
\mathcal E_b^*-(1-\rho)
=
\rho\left(1-\frac{\sin x}{x}\right).
\]

## Theorem 2.1E — Sharp uniform quadratic bounds

For every integer \(b\ge1\),

\[
\boxed{
\left(4-\frac8\pi\right)\rho\,2^{-2b}
\le
\mathcal E_b^*-(1-\rho)
\le
\frac{\pi^2}{6}\rho\,2^{-2b}.
}
\]

Both constants are optimal as uniform constants over \(b\ge1\).

### Proof

Use the identity

\[
\frac{\sin x}{x}
=
\int_0^1\cos(tx)\,dt.
\]

Therefore

\[
\frac{1-\operatorname{sinc}(x)}{x^2}
=
\int_0^1
t^2
\frac{1-\cos(tx)}{(tx)^2}\,dt.
\]

But

\[
\frac{1-\cos y}{y^2}
=
\frac12
\left(\frac{\sin(y/2)}{y/2}\right)^2.
\]

The function \(\sin z/z\) is decreasing on \((0,\pi)\), because

\[
\frac{d}{dz}\frac{\sin z}{z}
=
\frac{z\cos z-\sin z}{z^2},
\]

and

\[
\frac{d}{dz}(\sin z-z\cos z)
=
z\sin z>0.
\]

It follows that

\[
q(x)=\frac{1-\operatorname{sinc}(x)}{x^2}
\]

is decreasing on \((0,\pi/2]\).

Hence

\[
q(\pi/2)\le q(x)\le q(0^+)=\frac16.
\]

Now

\[
q(\pi/2)
=
\frac4{\pi^2}\left(1-\frac2\pi\right).
\]

Multiplying by

\[
x^2=\pi^2 2^{-2b}
\]

proves the stated bounds.

The lower constant is attained for \(b=1\); the upper constant is approached as \(b\to\infty\). \(\square\)

Numerically,

\[
4-\frac8\pi\approx1.4535209105,
\]

and

\[
\frac{\pi^2}{6}\approx1.6449340668.
\]

---

## 5.1. Higher-order expansion

The alternating Taylor series gives

\[
1-\operatorname{sinc}x
=
\frac{x^2}{6}
-\frac{x^4}{120}
+\frac{x^6}{5040}
-\cdots.
\]

For \(0\le x\le\pi/2\),

\[
\frac{x^2}{6}-\frac{x^4}{120}
\le
1-\operatorname{sinc}x
\le
\frac{x^2}{6}
-\frac{x^4}{120}
+\frac{x^6}{5040}.
\]

Thus

\[
\boxed{
\begin{aligned}
\mathcal E_b^*
={}&1-\rho
+\rho\frac{\pi^2}{6}2^{-2b}\\
&-\rho\frac{\pi^4}{120}2^{-4b}
+\mathcal R_b,
\end{aligned}
}
\]

where

\[
\boxed{
0\le\mathcal R_b\le
\rho\frac{\pi^6}{5040}2^{-6b}.
}
\]

In particular,

\[
\lim_{b\to\infty}
2^{2b}
\frac{\mathcal E_b^*-(1-\rho)}{\rho}
=
\frac{\pi^2}{6}
\]

whenever \(\rho>0\).

---

## 5.2. Numerical noiseless floor

| Bits \(b\) | Labels \(N\) | Optimal noiseless circular loss |
|---:|---:|---:|
| 1 | 2 | \(0.36338023\) |
| 2 | 4 | \(0.09968368\) |
| 3 | 8 | \(0.02550464\) |
| 4 | 16 | \(0.00641315\) |
| 6 | 64 | \(0.00040155\) |
| 8 | 256 | \(0.00002510\) |
| 10 | 1024 | \(0.00000157\) |

For nonzero noise, multiply the quantization contribution by \(\rho\) and add \(1-\rho\).

---

# 6. Axis-aligned quantization and orbit drift

## 6.1. Why the original bit-independent assertion is false

The proposed statement is

\[
\sup_{\theta}
\|\phi_{\mathrm{quant}}(e^{i\theta}Z)
-\phi_{\mathrm{quant}}(Z)\|_\infty
\ge c_{\mathrm{ax}}>0
\]

whenever boundary crossings occur.

A boundary crossing is a statement about a change of label. It is not necessarily a statement about a fixed magnitude of numerical displacement.

Consider a scalar axis quantizer

\[
Q_b(x)=\Delta_b\lfloor x/\Delta_b\rfloor,
\qquad
\Delta_b=2^{-b},
\]

with saturation outside its relevant bounded interval if needed.

Let

\[
Z_b=\frac{\Delta_b}{4}\in\mathbb C,
\]

and use the feature

\[
\phi_b(z)=Q_b(\operatorname{Re}z).
\]

Along the orbit,

\[
\operatorname{Re}(e^{i\theta}Z_b)
=
\frac{\Delta_b}{4}\cos\theta.
\]

The quantizer takes exactly the two values

\[
0,\qquad-\Delta_b.
\]

A boundary crossing occurs, but

\[
\boxed{
\sup_\theta|\phi_b(e^{i\theta}Z_b)-\phi_b(Z_b)|
=\Delta_b\longrightarrow0.
}
\]

This disproves a universal bit-independent numerical drift floor under the stated assumptions.

There is also a simpler obstruction: arbitrary multiplication of the representation by a positive scalar preserves boundary crossings and rescales its drift.

A numerical lower bound therefore requires an output normalization.

---

## 6.2. Corrected theorem I: separated code representation

Let

\[
Q:\mathsf Z\to\mathcal A
\]

be any finite-alphabet quantizer and let

\[
v:\mathcal A\to\mathbb R^p
\]

be its feature embedding.

Suppose distinct represented codes satisfy

\[
\|v(a)-v(a')\|_\infty\ge d_{\min}
\qquad(a\ne a').
\]

If some orbit rotation changes the label,

\[
Q(e^{i\theta_0}Z)\ne Q(Z),
\]

then

\[
\boxed{
\sup_\theta
\|v(Q(e^{i\theta}Z))-v(Q(Z))\|_\infty
\ge d_{\min}.
}
\]

### Proof

Evaluate the supremum at \(\theta_0\). \(\square\)

For a one-hot representation,

\[
v(a)=e_a,
\]

one has

\[
\|e_a-e_{a'}\|_\infty=1
\qquad(a\ne a').
\]

Consequently,

\[
\boxed{c_{\mathrm{ax}}=1}
\]

is exact, sharp, and independent of the bit budget.

The same conclusion holds for an unscaled binary label embedding under the \(\ell^\infty\) norm.

---

## 6.3. Corrected theorem II: numerical coordinate quantization

Suppose

\[
Q:\mathbb R\to\mathbb R
\]

has uniform approximation error

\[
|Q(x)-x|\le\eta
\]

on the relevant orbit interval.

Let

\[
z=re^{i\alpha},
\]

and consider the scalar axis feature

\[
\phi(z)=Q(\operatorname{Re}z).
\]

### Theorem 2.1F

\[
\boxed{
\sup_\theta
|\phi(e^{i\theta}z)-\phi(z)|
\ge
r+|\operatorname{Re}z|-2\eta.
}
\]

In particular,

\[
\boxed{
\sup_\theta
|\phi(e^{i\theta}z)-\phi(z)|
\ge r-2\eta.
}
\]

### Proof

Write \(x=\operatorname{Re}z\).

Along the rotation orbit, the real coordinate attains both \(r\) and \(-r\).

For \(y\in\{-r,r\}\), the reverse triangle inequality gives

\[
|Q(y)-Q(x)|
\ge |y-x|-2\eta.
\]

Taking the larger endpoint displacement,

\[
\max\{|r-x|,|-r-x|\}=r+|x|.
\]

This proves the result. \(\square\)

For nearest-neighbor rounding with step \(\Delta\),

\[
\eta=\frac{\Delta}{2}.
\]

Thus

\[
\boxed{
D_{\mathrm{ax}}(z)\ge r+|\operatorname{Re}z|-\Delta.
}
\]

If

\[
r\ge r_0>0,\qquad \Delta\le r_0/2,
\]

then

\[
\boxed{
D_{\mathrm{ax}}(z)\ge r_0/2.
}
\]

This is a valid bit-independent lower bound once the quantizer is sufficiently fine and the orbit amplitude is nondegenerate.

---

## 6.4. Both Cartesian coordinates

Let

\[
\phi(z)=
\bigl(Q(\operatorname{Re}z),Q(\operatorname{Im}z)\bigr).
\]

Then the preceding coordinatewise argument gives

\[
D_{\mathrm{ax}}(z)
\ge
r+\max\{|\operatorname{Re}z|,|\operatorname{Im}z|\}-2\eta.
\]

Since

\[
\max\{|\operatorname{Re}z|,|\operatorname{Im}z|\}
\ge\frac r{\sqrt2},
\]

we obtain

\[
\boxed{
D_{\mathrm{ax}}(z)
\ge
\left(1+\frac1{\sqrt2}\right)r-2\eta.
}
\]

For unquantized Cartesian coordinates, \(\eta=0\), this constant is sharp uniformly over all starting angles.

Indeed,

\[
\sup_\theta\|e^{i\theta}z-z\|_\infty
=
r+\max\{|\operatorname{Re}z|,|\operatorname{Im}z|\},
\]

and the minimum over the starting angle occurs when

\[
|\operatorname{Re}z|
=
|\operatorname{Im}z|
=
r/\sqrt2.
\]

---

## 6.5. Quotient features have exactly zero ideal orbit drift

For example,

\[
\phi_{\mathrm{inv}}(Z)
=
\left(
|Z_j|,\,
Z_j\overline{Z_k}
\right)_{j,k}
\]

satisfies

\[
\phi_{\mathrm{inv}}(e^{i\theta}Z)
=
\phi_{\mathrm{inv}}(Z).
\]

Consequently, every deterministic post-quantization of this feature remains invariant:

\[
Q(\phi_{\mathrm{inv}}(e^{i\theta}Z))
=
Q(\phi_{\mathrm{inv}}(Z)).
\]

Thus

\[
\boxed{
D_{\mathrm{inv}}(Z)=0
}
\]

in exact arithmetic.

This supplies the rigorous structural comparison relevant to the empirical `deconf` versus spectral/stream observations.

Importantly, **orbit drift and phase-estimation distortion are different quantities**. A representation can have large carrier-phase drift while still allowing a downstream decoder to recover relative phase accurately.

---

# Part II. Target Lemma 2.2(1) — Sharp Haar obstruction rate

# 7. Exact Fourier filtering

Let

\[
f:\mathbb R\to\mathbb C
\]

be \(2\pi\)-periodic and \(C^{1,1}\).

Assume

\[
|f'(x)-f'(y)|\le L|x-y|
\]

for all \(x,y\).

Define the operators

\[
A_Mf(\theta)
=
\frac1M\sum_{k=0}^{M-1}
f\left(\theta+\frac{2\pi k}{M}\right)
\]

and

\[
Af=
\frac1{2\pi}\int_0^{2\pi}f(t)\,dt.
\]

The Fourier coefficients are

\[
\widehat f_n
=
\frac1{2\pi}
\int_0^{2\pi}f(t)e^{-int}\,dt.
\]

Because \(f'\) is Lipschitz, \(f''\) exists almost everywhere and

\[
\|f''\|_{L^\infty}\le L.
\]

Integrating by parts twice,

\[
\widehat f_n
=
-\frac{\widehat{f''}_n}{n^2},
\qquad n\ne0.
\]

Hence

\[
\boxed{
|\widehat f_n|\le\frac L{n^2}.
}
\]

In particular the Fourier series is absolutely summable.

---

## 7.1. Character orthogonality

For every \(n\in\mathbb Z\),

\[
\frac1M\sum_{k=0}^{M-1}
e^{2\pi ink/M}
=
\begin{cases}
1,&M\mid n,\\
0,&M\nmid n.
\end{cases}
\]

Therefore

\[
A_Mf(\theta)
=
\sum_{j\in\mathbb Z}
\widehat f_{jM}e^{ijM\theta}
\]

and

\[
Af=\widehat f_0.
\]

Subtracting,

\[
\boxed{
(A_M-A)f(\theta)
=
\sum_{j\in\mathbb Z\setminus\{0\}}
\widehat f_{jM}e^{ijM\theta}.
}
\]

Consequently,

\[
\boxed{
\|(A_M-A)f\|_\infty
\le
\sum_{j\ne0}|\widehat f_{jM}|.
}
\]

For real-valued \(f\),

\[
\boxed{
\|(A_M-A)f\|_\infty
\le
2\sum_{j=1}^\infty|\widehat f_{jM}|.
}
\]

The factor two is necessary with the standard complex Fourier convention.

For instance, take

\[
f(\theta)=\cos(M\theta).
\]

Then

\[
A_Mf(\theta)=\cos(M\theta),
\qquad Af=0,
\]

but

\[
\sum_{j\ge1}|\widehat f_{jM}|=\frac12.
\]

Thus the one-sided Fourier inequality in the capsule is false as written.

---

## 7.2. Direct Fourier constant

Using the coefficient decay,

\[
\begin{aligned}
\|(A_M-A)f\|_\infty
&\le
\frac{2L}{M^2}\sum_{j=1}^\infty\frac1{j^2}\\
&=
\frac{\pi^2}{3}\frac L{M^2}.
\end{aligned}
\]

This proves the requested rate with explicit constant:

\[
\boxed{
\|(A_M-A)f\|_\infty
\le
\frac{\pi^2}{3}\frac L{M^2}.
}
\]

However, this constant is not optimal.

A sharp estimate must exploit the zero-mean constraint on \(f''\).

---

# 8. Sharp Peano-kernel theorem

## Theorem 2.2A — Sharp periodic trapezoidal inequality

Let \(f:\mathbb R\to\mathbb R\) be \(2\pi\)-periodic, continuously differentiable, with \(f'\) globally \(L\)-Lipschitz.

For every \(M\ge1\),

\[
\boxed{
\sup_{\theta\in\mathbb R}
\left|
\frac1M\sum_{k=0}^{M-1}
f\left(\theta+\frac{2\pi k}{M}\right)
-\frac1{2\pi}\int_0^{2\pi}f(t)\,dt
\right|
\le
\frac{\pi^2}{8M^2}L.
}
\]

The constant \(\pi^2/8\) is optimal for the class \(C^{1,1}\).

---

## 8.1. Reduction to one periodic cell

Let

\[
h=\frac{2\pi}{M}
\]

and define

\[
g(t)=\frac1M\sum_{k=0}^{M-1}f(t+kh).
\]

Then

\[
g(t+h)=g(t)
\]

because the summands cyclically permute.

Moreover,

\[
|g'(x)-g'(y)|
\le
\frac1M\sum_k
|f'(x+kh)-f'(y+kh)|
\le L|x-y|.
\]

Thus

\[
\|g''\|_\infty\le L
\]

almost everywhere.

The mean of \(g\) on a single period equals the mean of \(f\):

\[
\begin{aligned}
\frac1h\int_0^h g(t)\,dt
&=
\frac1{Mh}
\sum_{k=0}^{M-1}
\int_0^h f(t+kh)\,dt\\
&=
\frac1{2\pi}\int_0^{2\pi}f(t)\,dt.
\end{aligned}
\]

Hence it is enough to establish, for every \(h\)-periodic \(C^{1,1}\) function \(g\),

\[
\boxed{
\left|
g(0)-\frac1h\int_0^h g(t)\,dt
\right|
\le
\frac{Lh^2}{32}.
}
\]

Translation supplies the result for arbitrary \(\theta\).

---

## 8.2. Exact Peano kernel

Define

\[
K(t)=\frac{t(h-t)}{2h},
\qquad 0\le t\le h.
\]

Then

\[
K(0)=K(h)=0,
\]

\[
K'(0)=\frac12,
\qquad
K'(h)=-\frac12,
\]

and

\[
K''(t)=-\frac1h.
\]

Integration by parts twice gives

\[
\begin{aligned}
\int_0^h K(t)g''(t)\,dt
&=
-\int_0^h K'(t)g'(t)\,dt\\
&=
-[K'(t)g(t)]_0^h
+\int_0^h K''(t)g(t)\,dt\\
&=
\frac{g(h)+g(0)}2
-\frac1h\int_0^h g(t)\,dt\\
&=
g(0)-\frac1h\int_0^h g(t)\,dt.
\end{aligned}
\]

Thus

\[
\boxed{
g(0)-\overline g
=
\int_0^h K(t)g''(t)\,dt.
}
\]

The naive estimate is

\[
|g(0)-\overline g|
\le
L\int_0^h K(t)\,dt
=
\frac{Lh^2}{12}.
\]

This reproduces the Fourier constant

\[
\frac{\pi^2}{3}.
\]

The improvement comes from periodicity of \(g'\).

---

## 8.3. Optimal centering of the kernel

Because \(g'\) is periodic,

\[
\int_0^h g''(t)\,dt
=
g'(h)-g'(0)=0.
\]

Therefore, for every constant \(c\),

\[
g(0)-\overline g
=
\int_0^h(K(t)-c)g''(t)\,dt.
\]

Consequently,

\[
|g(0)-\overline g|
\le
L\inf_{c\in\mathbb R}
\int_0^h|K(t)-c|\,dt.
\]

The minimizing constant is a median of the values of \(K\).

Since \(K\) is symmetric and increases on \([0,h/2]\), the median is

\[
c_*=K(h/4)=\frac{3h}{32}.
\]

Indeed,

\[
K(t)\ge c_*
\quad\Longleftrightarrow\quad
t\in[h/4,3h/4].
\]

The positive and negative sets of \(K-c_*\) thus have equal length.

It remains to calculate

\[
\int_0^h
\left|
\frac{t(h-t)}{2h}-\frac{3h}{32}
\right|dt.
\]

Set \(t=hx\). Then

\[
\int_0^h|K(t)-c_*|\,dt
=
h^2
\int_0^1
\left|\frac{x(1-x)}2-\frac3{32}\right|dx.
\]

Let

\[
p(x)=\frac{x(1-x)}2-\frac3{32}.
\]

An antiderivative is

\[
P(x)=\frac{x^2}{4}-\frac{x^3}{6}-\frac{3x}{32}.
\]

The relevant values are

\[
P(0)=0,\qquad
P(1/4)=-\frac1{96},
\qquad
P(1/2)=-\frac1{192}.
\]

By symmetry,

\[
\begin{aligned}
\int_0^1|p(x)|\,dx
&=
2\left(
-\int_0^{1/4}p(x)\,dx+
\int_{1/4}^{1/2}p(x)\,dx
\right)\\
&=
2\left(
\frac1{96}+\frac1{192}
\right)\\
&=\frac1{32}.
\end{aligned}
\]

Therefore

\[
\boxed{
\int_0^h|K(t)-c_*|\,dt=\frac{h^2}{32}.
}
\]

It follows that

\[
|g(0)-\overline g|
\le\frac{Lh^2}{32}.
\]

Since

\[
h=\frac{2\pi}{M},
\]

we conclude

\[
\boxed{
\|(A_M-A)f\|_\infty
\le
\frac{\pi^2}{8M^2}L.
}
\]

This proves the inequality. \(\square\)

---

# 9. Sharpness and explicit extremizer

The preceding constant is not merely an improved bound.

It is the exact operator norm.

Define \(g\) on \([0,h]\) by

\[
g(t)=
\begin{cases}
-\dfrac L2t^2,
&0\le t\le h/4,\\[6pt]
\dfrac L2(t-h/2)^2-\dfrac{Lh^2}{16},
&h/4\le t\le3h/4,\\[6pt]
-\dfrac L2(t-h)^2,
&3h/4\le t\le h.
\end{cases}
\]

Extend \(g\) periodically with period \(h\).

The values and first derivatives agree at the breakpoints.

Moreover,

\[
g(0)=g(h)=0,\qquad
g'(0)=g'(h)=0.
\]

Its second derivative is

\[
g''(t)=
\begin{cases}
-L,&0<t<h/4,\\
+L,&h/4<t<3h/4,\\
-L,&3h/4<t<h.
\end{cases}
\]

Thus

\[
g''(t)=L\,\operatorname{sgn}(K(t)-c_*)
\]

almost everywhere.

It follows that

\[
\begin{aligned}
g(0)-\overline g
&=
\int_0^h(K-c_*)g''\,dt\\
&=
L\int_0^h|K-c_*|\,dt\\
&=
\frac{Lh^2}{32}.
\end{aligned}
\]

Now take \(f=g\) repeated over \(M\) periods.

Then \(f\) is \(2\pi\)-periodic and

\[
A_Mf(0)=f(0)=0,
\]

while

\[
Af=-\frac{Lh^2}{32}.
\]

Consequently,

\[
\boxed{
|A_Mf(0)-Af|
=
\frac{\pi^2}{8M^2}L.
}
\]

This proves sharpness.

The same constant remains sharp as a supremum over smooth periodic functions: periodic convolution with a smooth nonnegative approximate identity gives smooth approximations to this extremizer, does not increase the Lipschitz constant of its derivative, and converges uniformly.

---

# 10. Vector-valued and action-uniform formulation

Suppose

\[
F:U_{\mathrm{act}}\times\mathbb R\to\mathbb R^p
\]

is periodic in its second argument and

\[
\sup_u
\|\partial_\theta F(u;\theta)
-\partial_\theta F(u;\theta')\|_\infty
\le
L_{\mathrm{lip}}|\theta-\theta'|.
\]

Applying Theorem 2.2A to every coordinate yields

\[
\boxed{
\sup_{u,\theta}
\left\|
\frac1M\sum_{k=0}^{M-1}
F\left(u;\theta+\frac{2\pi k}{M}\right)
-
\frac1{2\pi}\int_0^{2\pi}F(u;t)\,dt
\right\|_\infty
\le
\frac{\pi^2L_{\mathrm{lip}}}{8M^2}.
}
\]

The same result holds for complex-valued outputs by applying the real scalar result to a norming real projection of the error.

With the identifications in the capsule,

\[
\boxed{
\sup_{u,\theta}
\|
(\Pi_{V_{C_M}^\perp}-\Pi_{V_{U(1)}^\perp})
F(u)(\theta)
\|_\infty
\le
\frac{\pi^2L_{\mathrm{lip}}}{8M^2}.
}
\]

Here the identification presupposes that the displayed projections are exactly the corresponding Haar averaging operators.

---

# 11. Sharp minimax tolerance threshold

Let

\[
\delta_M=\frac{\pi^2 L_{\mathrm{lip}}}{8M^2}.
\]

To ensure

\[
\delta_M\le\delta_{\mathrm{tol}},
\]

it is sufficient to choose

\[
\boxed{
M\ge
\max\left\{
2,
\left\lceil
\frac{\pi}{2\sqrt2}
\sqrt{\frac{L_{\mathrm{lip}}}{\delta_{\mathrm{tol}}}}
\right\rceil
\right\}.
}
\]

The universal prefactor is

\[
\boxed{
C_{\mathrm{sharp}}=\frac{\pi}{2\sqrt2}
\approx1.1107207345.
}
\]

The constant is sharp in the underlying averaging error inequality.

---

## 11.1. Transfer of an obstruction functional

Suppose

\[
D_g(u)=\|\Pi_g H(u)\|_\infty
\]

for a residual

\[
H(u)=b_{\mathrm{tgt}}-F(u).
\]

If \(H\) satisfies the derivative-Lipschitz hypothesis, then

\[
\begin{aligned}
|D_{C_M}(u)-D_{U(1)}(u)|
&\le
\|(\Pi_{C_M}-\Pi_{U(1)})H(u)\|_\infty\\
&\le\delta_M.
\end{aligned}
\]

Therefore

\[
D_{C_M}(u)\ge D_{U(1)}(u)-\delta_M.
\]

Taking infima over a common action set,

\[
\boxed{
\inf_uD_{C_M}(u)
\ge
\inf_uD_{U(1)}(u)-\delta_M.
}
\]

Likewise,

\[
\boxed{
\left|
\inf_uD_{C_M}(u)
-
\inf_uD_{U(1)}(u)
\right|
\le\delta_M.
}
\]

The same argument applies to fixed-domain combinations of nested suprema and infima.

For a phase-independent target \(b_{\mathrm{tgt}}\), no additional derivative bound is required beyond that of \(F\).

If the feasible policy classes themselves change with the group, the quantitative projection estimate alone does not establish an equivalence of the associated minimax values. An inclusion or approximation argument for the feasible sets is additionally required.

---

## 11.2. An even stronger one-sided observation

For ordinary Haar averages,

\[
A A_M=A.
\]

Since \(A\) is an \(\ell^\infty\)-contraction,

\[
\|Af\|_\infty
=
\|A(A_Mf)\|_\infty
\le
\|A_Mf\|_\infty.
\]

Hence

\[
\boxed{
\|\Pi_{U(1)}f\|_\infty
\le
\|\Pi_{C_M}f\|_\infty.
}
\]

Thus, for obstruction norms on the same residual and the same action domain, the continuous obstruction is already a lower bound for the discrete obstruction without approximation loss.

The sharp \(M^{-2}\) estimate controls the reverse discrepancy.

This distinction may simplify the `M01` transfer argument considerably.

---

# 12. Higher regularity

If \(f\) is \(2\pi\)-periodic and

\[
\|f^{(s)}\|_\infty\le L_s
\]

for some integer \(s\ge2\), repeated integration by parts gives

\[
|\widehat f_n|
\le
\frac{L_s}{|n|^s}.
\]

Therefore

\[
\boxed{
\|(A_M-A)f\|_\infty
\le
\frac{2\zeta(s)L_s}{M^s}.
}
\]

This is an explicit higher-order estimate, not generally the sharp constant.

For \(s=2\), the sharp periodic result proved above improves

\[
2\zeta(2)=\frac{\pi^2}{3}
\]

to

\[
\frac{\pi^2}{8}.
\]

---

# Part III. Target Lemma 2.2(2) — Continuous-to-discrete greedy gap

# 13. What the supplied information does and does not establish

The capsule supplies summaries of:

- Theorem 254: a seven-line conic transcendence obstruction.
- Theorem 264: an equality theorem for separated projections.
- Theorem 272: heterogeneous-dimension density cases.
- Theorems 301–302: countable algebraic curves.
- A three-sheet multi-cycle retention defect of \(1/4\).

It does not supply the full definitions or hypotheses of these results.

In particular, the following objects are not fully specified:

1. The precise definition of a Theory B likelihood measure.
2. The meaning of \(\delta_0=0\).
3. Whether all remaining experiments must be conditionally independent given the target.
4. The definition of an admissible finite approximation.
5. The exact worst-case ratio functional.
6. How adversarial ties are selected at histories of zero or positive probability.
7. Whether finite likelihood entries can be arbitrary real numbers or must belong to an algebraic field.
8. The incidence equations in Theorem 254.
9. The class of perturbations quantified over in the \(1/4\) defect.
10. Whether a valid approximating channel must retain the original rotation-orbit representation.

These distinctions matter mathematically.

I will analyze the canonical bounded-likelihood Bayesian experiment model and give results demonstrating precisely where the proposed approximation routes succeed and fail. I will not identify these conditional results with a complete proof of an unspecified Theory B theorem.

---

# 14. Abstract formulation of the greedy-ratio problem

Let

\[
X\in\{1,\ldots,m\}
\]

be a target with prior \(\pi\).

Suppose there are finitely many available experiments \(i\in\mathcal I\).

Each experiment has conditional likelihood measures

\[
P_i^x(dz).
\]

For the analysis in this part, assume observations are conditionally independent given \(X\).

Write

\[
G_i(p)=I_p(X;Z_i)
\]

for the one-step information gain at posterior \(p\).

The greedy correspondence is

\[
\mathcal G(p,S)
=
\operatorname*{argmax}_{i\in S}G_i(p),
\]

where \(S\subseteq\mathcal I\) is the set of available experiments.

Define the optimal continuation value

\[
V^*_0(p,S)=0
\]

and recursively

\[
V^*_k(p,S)
=
\max_{i\in S}
\left[
G_i(p)
+
\mathbb E_{p,i}
V^*_{k-1}(p_{i,Z_i},S\setminus\{i\})
\right].
\]

For adversarial greedy tie-breaking, define

\[
V^-_0(p,S)=0
\]

and

\[
\boxed{
V^-_k(p,S)
=
\min_{i\in\mathcal G(p,S)}
\left[
G_i(p)
+
\mathbb E_{p,i}
V^-_{k-1}(p_{i,Z_i},S\setminus\{i\})
\right].
}
\]

A standard per-instance ratio is

\[
r(\mathcal P)
=
\frac{V^-_k(\pi,\mathcal I)}
{V^*_k(\pi,\mathcal I)}
\]

for positive denominator.

The associated extremal constants are

\[
R_c=\inf_{\mathcal P\in\mathfrak C}r(\mathcal P),
\]

and

\[
R_{\mathrm{greedy}}
=
\inf_{\mathcal P\in\mathfrak D}r(\mathcal P),
\]

where

\[
\mathfrak D\subseteq\mathfrak C
\]

are finite-alphabet versus general admissible experiment classes.

Automatically,

\[
\boxed{R_c\le R_{\mathrm{greedy}}.}
\]

The difficult direction is the reverse inequality.

---

# 15. The correct approximation criterion

A complete density argument does not require preservation of the entire channel or every posterior incidence relation.

It is sufficient to approximate the relevant values in the correct directions.

## Proposition 2.2B — One-sided value approximation criterion

Suppose that for every \(\mathcal P\in\mathfrak C\) with \(V^*(\mathcal P)>0\) and every \(\varepsilon>0\), there exists a finite-alphabet instance \(\mathcal Q\in\mathfrak D\) such that

\[
V^*(\mathcal Q)\ge V^*(\mathcal P)-\varepsilon
\]

and

\[
V^-(\mathcal Q)\le V^-(\mathcal P)+\varepsilon.
\]

Then

\[
R_c=R_{\mathrm{greedy}}.
\]

### Proof

Fix \(\mathcal P\) and choose

\[
0<\varepsilon<V^*(\mathcal P).
\]

Then

\[
R_{\mathrm{greedy}}
\le
r(\mathcal Q)
\le
\frac{V^-(\mathcal P)+\varepsilon}
{V^*(\mathcal P)-\varepsilon}.
\]

Letting \(\varepsilon\downarrow0\),

\[
R_{\mathrm{greedy}}\le r(\mathcal P).
\]

Taking the infimum over \(\mathcal P\),

\[
R_{\mathrm{greedy}}\le R_c.
\]

Combine this with the automatic opposite inequality. \(\square\)

### Important consequence

Exact preservation of all seven posterior lines is sufficient only if it implies these value inequalities.

It is not logically necessary unless one proves a separate rigidity theorem connecting the value inequalities to those incidence constraints.

This identifies the first gap between the seven-line obstruction and a strict greedy-ratio separation.

---

# 16. Canonical likelihood-vector representation

For an experiment \(i\), choose a dominating probability measure

\[
\lambda_i=\frac1m\sum_{x=1}^m P_i^x.
\]

The likelihood vector is

\[
w_i(z)=
\left(
\frac{dP_i^1}{d\lambda_i}(z),
\ldots,
\frac{dP_i^m}{d\lambda_i}(z)
\right).
\]

Then

\[
\sum_{x=1}^m w_{i,x}(z)=m
\]

almost surely.

Let

\[
\mu_i=(w_i)_\#\lambda_i
\]

be the distribution of likelihood vectors.

The normalization equations are

\[
\int w_x\,d\mu_i(w)=1,
\qquad x=1,\ldots,m.
\]

Suppose the pointwise row-ratio cap is

\[
\frac{w_x}{w_y}\le L_{\mathrm{rat}}
\]

for every \(x,y\).

Writing

\[
L=L_{\mathrm{rat}},
\]

the admissible likelihood vectors lie in a compact convex polytope

\[
K=
\left\{
w\in\mathbb R_{\ge0}^m:
\sum_xw_x=m,\quad w_x\le Lw_y\ \forall x,y
\right\}.
\]

Indeed,

\[
\boxed{
\frac1L\le w_x\le L.
}
\]

The posterior update is

\[
T(p,w)_x=
\frac{p_xw_x}{p\cdot w}.
\]

Since

\[
p\cdot w\ge1/L,
\]

the map is jointly continuous and uniformly well-conditioned on the compact domain.

---

## 16.1. One-step information as a linear functional of the likelihood measure

Define

\[
\Gamma(p,w)
=
\sum_xp_xw_x
\log\frac{w_x}{p\cdot w}.
\]

Then

\[
\boxed{
G_i(p)
=
\int_K\Gamma(p,w)\,d\mu_i(w).
}
\]

For fixed posterior \(p\), the information gain is linear in the experiment measure.

Equivalently,

\[
\Gamma(p,w)
=
\sum_xp_xw_x\log w_x
-
(p\cdot w)\log(p\cdot w).
\]

Differentiating with respect to a likelihood coordinate,

\[
\frac{\partial\Gamma}{\partial w_j}
=
p_j\log\frac{w_j}{p\cdot w}.
\]

Since the likelihood ratio cap implies

\[
\frac1L\le\frac{w_j}{p\cdot w}\le L,
\]

we obtain

\[
\left|
\frac{\partial\Gamma}{\partial w_j}
\right|
\le p_j\log L.
\]

Summing over \(j\),

\[
\boxed{
|\Gamma(p,w)-\Gamma(p,v)|
\le
(\log L)\|w-v\|_\infty.
}
\]

The bound holds uniformly in \(p\).

This is particularly useful for quantitative discretization.

---

# 17. Weak approximation is easy for the underlying experiments

Partition \(K\) into finitely many measurable cells \(C_j\) of diameter at most \(\eta\) in \(\ell^\infty\).

For each cell with positive mass, define its barycenter

\[
\bar w_j
=
\frac1{\mu(C_j)}
\int_{C_j}w\,d\mu(w).
\]

Set

\[
\mu_\eta
=
\sum_j\mu(C_j)\delta_{\bar w_j}.
\]

Because \(K\) is convex,

\[
\bar w_j\in K.
\]

The likelihood normalization is preserved exactly:

\[
\int w\,d\mu_\eta(w)
=
\int w\,d\mu(w)
=
\mathbf1.
\]

The row-ratio cap is also preserved exactly.

Furthermore,

\[
\|w-\bar w_j\|_\infty\le\eta
\]

for \(w\in C_j\). Therefore,

\[
\boxed{
\sup_p
|G_\eta(p)-G(p)|
\le
\eta\log L.
}
\]

This is a constructive finite-alphabet approximation.

It does not depend on algebraicity of the underlying curve.

It does not require algebraic approximations to transcendental support points.

It preserves bounded row ratios and likelihood normalization exactly.

However, it need not preserve greedy ties.

---

# 18. Optimal-value convergence

The posterior map satisfies an explicit stability bound.

For \(p,q\in\Delta_m\) and \(w,v\in K\),

\[
\begin{aligned}
\|T(p,w)-T(q,v)\|_1
&\le
2L\|p\odot w-q\odot v\|_1\\
&\le
2L\left(L\|p-q\|_1+\|w-v\|_\infty\right).
\end{aligned}
\]

Thus

\[
\boxed{
\|T(p,w)-T(q,v)\|_1
\le
2L^2\|p-q\|_1+2L\|w-v\|_\infty.
}
\]

For a fixed read budget \(k\), posterior errors tend uniformly to zero under coupled barycentric approximations.

More generally:

## Proposition 2.2C — Continuity of the optimal finite-horizon value

Suppose each \(\mu_i^{(d)}\) converges weakly to \(\mu_i\) on the common compact likelihood domain \(K\). Then

\[
\boxed{
V_k^{*,(d)}\longrightarrow V_k^*
}
\]

uniformly over the posterior simplex and finite available-experiment sets.

### Proof

Proceed by induction on \(k\).

The case \(k=0\) is immediate.

Suppose the result holds for \(k-1\). For action \(i\), its optimal continuation value is

\[
Q_{k,i}(p)
=
G_i(p)+
\int_K(p\cdot w)
V_{k-1}^*(T(p,w),S\setminus\{i\})
\,d\mu_i(w).
\]

The integrand is jointly continuous on the compact product \(\Delta_m\times K\).

Consequently, weak convergence of \(\mu_i^{(d)}\) implies convergence of these integrals uniformly in \(p\).

To see uniformity explicitly, the family of integrands indexed by \(p\) is compact in the supremum norm by joint continuity on a compact domain. A finite \(\varepsilon\)-net reduces uniform convergence to convergence of finitely many continuous test functions.

The induction hypothesis controls replacement of \(V_{k-1}^{*,(d)}\) by \(V_{k-1}^*\).

Therefore every action value converges uniformly.

Finally,

\[
|\max_i a_i-\max_i b_i|
\le
\max_i|a_i-b_i|,
\]

so the optimal values converge uniformly. \(\square\)

The obstacle is therefore not the denominator of the greedy ratio in this model.

It is the adversarial greedy numerator.

---

# 19. Adversarial greedy ties are a genuine discontinuity

Let two actions have gains

\[
G_1(\mathcal P)=G_2(\mathcal P)
\]

at some posterior.

Suppose their greedy continuation values are

\[
Q_1(\mathcal P)<Q_2(\mathcal P).
\]

Then the adversarial greedy value chooses action \(1\):

\[
V^-(\mathcal P)=Q_1(\mathcal P).
\]

If an arbitrarily small perturbation causes

\[
G_2(\mathcal P_d)>G_1(\mathcal P_d),
\]

then

\[
V^-(\mathcal P_d)=Q_2(\mathcal P_d).
\]

Even if all individual action gains and action continuation values converge,

\[
\lim_{d\to\infty}V^-(\mathcal P_d)
=
Q_2(\mathcal P)
>
V^-(\mathcal P).
\]

This is the central reason why ordinary weak approximation is insufficient.

---

# 20. Explicit bounded-likelihood counterexample to unrestricted tie stability

The following example uses an ordinary finite Bayesian experiment. It is a counterexample to the proposed weak-approximation proof principle, not a counterexample to \(R_c=R_{\mathrm{greedy}}\).

It is useful because the discontinuity can be verified exactly with elementary functions.

## 20.1. Binary symmetric information function

Let

\[
X\in\{-1,+1\}
\]

be uniform.

A binary symmetric experiment of reliability \(r\in(0,1)\) outputs \(Y\in\{-1,+1\}\) with

\[
\Pr(Y=y\mid X=x)=\frac{1+rxy}{2}.
\]

Its mutual information in nats is

\[
f(r)
=
\frac12\left[
(1+r)\log(1+r)
+
(1-r)\log(1-r)
\right].
\]

We have

\[
f'(r)=\operatorname{arctanh}(r)>0.
\]

Also,

\[
\boxed{
f(r)=
\sum_{n=1}^\infty
\frac{r^{2n}}{(2n)(2n-1)}.
}
\]

Select

\[
a=\frac12,\qquad b=\frac9{10},
\qquad
p=\frac{f(a)}{f(b)}.
\]

Then

\[
0<p<1.
\]

Construct three conditionally independent experiments:

- \(A\): binary symmetric reliability \(a\).
- \(B_1\): with probability \(p\), binary symmetric reliability \(b\); otherwise output an explicitly flagged erasure.
- \(B_2\): an independent copy of \(B_1\).

Every informative output has row ratio at most

\[
\frac{1+b}{1-b}=19.
\]

The erasure output has likelihood ratio \(1\).

Thus

\[
\boxed{
B_{\log}=\log19
}
\]

is sufficient.

By construction,

\[
G_A=G_{B_1}=G_{B_2}=f(a)=:c.
\]

---

## 20.2. Joint values of two experiments

For conditionally independent observations \(Y_1,Y_2\) given \(X\),

\[
I(X;Y_1,Y_2)
=
I(X;Y_1)+I(X;Y_2)-I(Y_1;Y_2).
\]

For binary symmetric channels with reliabilities \(r,s\), the marginal observation correlation is \(rs\). Therefore

\[
I(Y_1;Y_2)=f(rs).
\]

The flagged erasure experiments consequently satisfy

\[
\boxed{
V_{AB}=2c-pf(ab)
}
\]

and

\[
\boxed{
V_{BB}=2c-p^2f(b^2).
}
\]

We now show

\[
V_{BB}>V_{AB}.
\]

---

## 20.3. Strict comparison proof

For \(0<b<1\), the function

\[
r\longmapsto \frac{f(br)}{f(r)}
\]

is strictly decreasing on \((0,1)\).

To see this, write

\[
f(r)=\sum_{n\ge1}c_nr^{2n},
\qquad c_n>0.
\]

Define probability weights

\[
q_n(r)=\frac{c_nr^{2n}}{f(r)}.
\]

Then

\[
\frac{f(br)}{f(r)}
=
\sum_nq_n(r)b^{2n}.
\]

Differentiating with respect to \(\log r\),

\[
\frac d{d\log r}
\frac{f(br)}{f(r)}
=
2\operatorname{Cov}_{q(r)}(n,b^{2n}).
\]

Since \(n\) is strictly increasing and \(b^{2n}\) is strictly decreasing, their covariance is strictly negative.

Explicitly,

\[
2\operatorname{Cov}(U,V)
=
\sum_{n,j}q_nq_j(U_n-U_j)(V_n-V_j),
\]

and every off-diagonal term is negative.

Therefore, since \(a<b\),

\[
\frac{f(ab)}{f(a)}
>
\frac{f(b^2)}{f(b)}.
\]

Using \(p=f(a)/f(b)\),

\[
f(ab)>pf(b^2).
\]

Multiplying by \(p\),

\[
pf(ab)>p^2f(b^2).
\]

Hence

\[
\boxed{
V_{BB}>V_{AB}.
}
\]

---

## 20.4. Adversarial greedy discontinuity at budget two

If greedy chooses \(A\) first, its second choice must be one of the \(B\)'s, and its value is

\[
V_{AB}.
\]

If greedy chooses \(B_1\) first, the policy that always chooses \(B_2\) next is feasible. The final-step greedy maximizer has value at least that of this policy.

Thus its continuation value is at least

\[
V_{BB}>V_{AB}.
\]

By symmetry, the same holds starting with \(B_2\).

Consequently, adversarial greedy chooses \(A\) first, and

\[
\boxed{
V^-_2=V_{AB}.
}
\]

Now perturb the reliability of \(A\) downward:

\[
a_\varepsilon=a-\varepsilon,
\qquad \varepsilon>0.
\]

Leave both \(B\)'s unchanged.

Then

\[
f(a_\varepsilon)<f(a)=G_B.
\]

Greedy must begin with a \(B\).

Its value is at least the value of choosing the other \(B\) next, so

\[
V^-_{2,\varepsilon}\ge V_{BB}.
\]

Therefore

\[
\boxed{
\liminf_{\varepsilon\downarrow0}
V^-_{2,\varepsilon}
-
V^-_2
\ge
pf(ab)-p^2f(b^2)>0.
}
\]

The experiment laws converge even in total variation.

The greedy value nevertheless fails to converge.

---

## 20.5. Python verification recipe

```python
import math

def f(r):
    return 0.5 * (
        (1 + r) * math.log1p(r)
        + (1 - r) * math.log1p(-r)
    )

a = 0.5
b = 0.9
p = f(a) / f(b)
c = f(a)

V_AB = 2 * c - p * f(a * b)
V_BB = 2 * c - p * p * f(b * b)

print("a =", a)
print("b =", b)
print("p =", p)
print("row ratio cap =", (1 + b) / (1 - b))
print("gain A =", f(a))
print("gain B =", p * f(b))
print("V_AB =", V_AB)
print("V_BB =", V_BB)
print("strict jump lower bound =", V_BB - V_AB)

assert 0 < p < 1
assert abs(f(a) - p * f(b)) < 1e-14
assert V_BB > V_AB

for eps in [1e-2, 1e-4, 1e-6, 1e-8]:
    gain_A = f(a - eps)
    gain_B = p * f(b)

    print(
        "eps =", eps,
        "gain advantage for B =", gain_B - gain_A,
        "greedy value lower bound =", V_BB
    )

    assert gain_B > gain_A
```

This witness is intentionally small. It isolates the mechanism that makes the high-budget approximation problem difficult.

It does **not** demonstrate a continuous-to-discrete extremal-ratio separation, because the limiting tied instance is itself finite-alphabet.

---

# 21. A continuous \(U(1)\)-parameterized version of the tie mechanism

The preceding example can also be smoothed into positive continuous likelihood curves.

Let

\[
X\in\{-1,+1\}
\]

be uniform, and let a channel have likelihood

\[
P_x(d\theta)
=
(1+xr(\theta))\frac{d\theta}{2\pi},
\]

where

\[
r(\theta+\pi)=-r(\theta)
\]

and

\[
|r(\theta)|\le b<1.
\]

Then the likelihood is normalized because

\[
\int_0^{2\pi}r(\theta)\,d\theta=0.
\]

Its pointwise likelihood-ratio cap is

\[
\frac{1+b}{1-b}.
\]

Its information gain is

\[
\boxed{
G(r)=\frac1{2\pi}
\int_0^{2\pi}f(r(\theta))\,d\theta.
}
\]

For two conditionally independent such channels,

\[
\boxed{
I(Y_r;Y_s)
=
\frac1{(2\pi)^2}
\int_0^{2\pi}\int_0^{2\pi}
f(r(\theta)s(\varphi))
\,d\theta\,d\varphi.
}
\]

The formula follows because the joint density relative to the product Haar marginal is

\[
1+r(\theta)s(\varphi),
\]

and the half-period antisymmetry pairs positive and negative products.

### Explicit smooth family

Set

\[
s_\tau(\theta)=\tanh(\tau\cos\theta).
\]

Then

\[
s_\tau(\theta+\pi)=-s_\tau(\theta).
\]

For the \(A\) experiment, use

\[
r_{A,\tau}(\theta)=a_\tau s_\tau(\theta).
\]

For the \(B\) experiments, use

\[
r_{B,\tau}(\theta)
=
b\,s_\tau(\theta)
\frac{1+\tanh(\tau(\cos^2\theta-c_p))}{2},
\]

where

\[
c_p=\cos^2(\pi p/2).
\]

As \(\tau\to\infty\),

\[
s_\tau(\theta)\to\operatorname{sgn}(\cos\theta)
\]

almost everywhere, and the second factor tends to

\[
\mathbf1_{\{|\cos\theta|>\cos(\pi p/2)\}}.
\]

That active set has normalized Haar measure \(p\).

Choose \(a_\tau\) such that

\[
G(r_{A,\tau})=G(r_{B,\tau}).
\]

For all sufficiently large \(\tau\), such an \(a_\tau\) exists by the intermediate value theorem, and

\[
a_\tau\to a.
\]

Dominated convergence gives

\[
V_{AB,\tau}\to V_{AB},
\qquad
V_{BB,\tau}\to V_{BB}.
\]

Since the limiting difference is strictly positive,

\[
\boxed{
V_{BB,\tau}>V_{AB,\tau}
}
\]

for sufficiently large finite \(\tau\).

Thus the adverse-tie discontinuity is not an artifact of finite outcome alphabets: it can occur with smooth likelihood curves parameterized by \(U(1)\).

This family belongs to the ordinary bounded-likelihood circle-parameterized model. Whether it satisfies every additional geometric requirement of the specific Theory B rotation-group subclass cannot be determined from the capsule.

### Numerical recipe for the smooth family

```python
import numpy as np

def f(r):
    r = np.asarray(r)
    return 0.5 * (
        (1 + r) * np.log1p(r)
        + (1 - r) * np.log1p(-r)
    )

a = 0.5
b = 0.9
p = float(f(a) / f(b))

N = 2048
tau = 100.0

theta = 2 * np.pi * np.arange(N) / N
c = np.cos(theta)

s = np.tanh(tau * c)
cp = np.cos(np.pi * p / 2)**2

gate = 0.5 * (1 + np.tanh(tau * (c*c - cp)))
rB = b * s * gate

target = np.mean(f(rB))

lo, hi = 0.0, b

for _ in range(80):
    mid = (lo + hi) / 2
    if np.mean(f(mid * s)) < target:
        lo = mid
    else:
        hi = mid

a_tau = (lo + hi) / 2
rA = a_tau * s

def redundancy(r, q, block=128):
    total = 0.0
    for start in range(0, len(r), block):
        x = r[start:start+block, None] * q[None, :]
        total += np.sum(f(x))
    return total / (len(r) * len(q))

GA = np.mean(f(rA))
GB = np.mean(f(rB))

VAB = GA + GB - redundancy(rA, rB)
VBB = 2 * GB - redundancy(rB, rB)

print("N =", N)
print("tau =", tau)
print("a_tau =", a_tau)
print("GA, GB =", GA, GB)
print("tie residual =", abs(GA - GB))
print("VAB =", VAB)
print("VBB =", VBB)
print("jump candidate =", VBB - VAB)
```

The numerical recipe is a finite-precision verification of the mechanism, not an interval-certified verification of a Theory B gap.

---

# 22. What weak approximation can prove: the strict-greedy case

There is a strong positive theorem available when ties do not occur along the relevant greedy trajectories.

## Theorem 2.2D — Almost-sure strict greedy decisions imply discrete approximation

Assume the canonical bounded-likelihood setting above.

Suppose that for the continuous experiment, at every history reached by its greedy policy before the read budget is exhausted, the maximizing action is unique almost surely.

Then barycentric finite-alphabet approximation yields

\[
\boxed{
V^{-,(d)}_k\to V^-_k
}
\]

and

\[
\boxed{
V^{*,(d)}_k\to V^*_k.
}
\]

Consequently, if \(V^*_k>0\),

\[
r(\mathcal P_d)\to r(\mathcal P).
\]

### Proof

Construct all potential experiment outcomes conditionally independently on a common probability space.

For each experiment, apply its finite barycentric quantizer to the original observation. This is a genuine coarsening of the original channel.

For any fixed action sequence of length at most \(k\), the corresponding posterior under the quantized observations converges to its original posterior.

The uniform posterior stability bound establishes this directly.

The one-step information-gain functions converge uniformly, and the limiting gain functions are continuous in \(p\).

At the initial posterior the unique maximizer has some strict margin

\[
\gamma_0>0.
\]

Therefore, for sufficiently fine quantization, the initial discrete greedy action agrees with the original greedy action.

At the next visited posterior, uniqueness holds almost surely. For each such sample, its realized greedy margin is strictly positive, so the discrete action again agrees for sufficiently fine approximation.

Proceed inductively over the finite horizon.

With probability one, the full discrete greedy action sequence eventually agrees with the continuous one, and the visited posteriors converge.

The cumulative information gains are bounded, for example by \(k\log m\) as a pathwise bound on the sum of conditional expected one-step information quantities.

Dominated convergence therefore gives convergence of the greedy value.

Optimal-value convergence follows from Proposition 2.2C. \(\square\)

### Consequence for the seven-line problem

A strict separation witness cannot rely solely on generic near-intersections of posterior curves.

It must exploit ties that genuinely contribute to the adversarial greedy value.

In particular, if the relevant tie sets have zero probability along the greedy trajectory, ordinary finite approximation bypasses exact reconstruction of those sets.

---

# 23. Analytic rotation curves and the positive-measure tie obstruction

Suppose a history is parameterized by

\[
\boldsymbol\theta=(\theta_1,\ldots,\theta_t)
\]

with a density relative to Haar measure on a torus.

Suppose the likelihood vectors of the selected experiments depend real-analytically on their angles and are strictly positive.

Then the posterior

\[
p(\boldsymbol\theta)
\]

is real analytic.

Under the bounded-likelihood hypothesis, the gain function

\[
G_i(p)=
\int\left[
\sum_xp_xw_x\log w_x
-
(p\cdot w)\log(p\cdot w)
\right]d\mu_i(w)
\]

is real analytic on a neighborhood of the posterior simplex relative to its affine span.

The reason is that

\[
p\cdot w\ge1/L
\]

uniformly, giving a common neighborhood where the logarithm has a uniformly convergent local power series.

Therefore

\[
D_{ij}(\boldsymbol\theta)
=
G_i(p(\boldsymbol\theta))
-
G_j(p(\boldsymbol\theta))
\]

is real analytic.

A nonzero real-analytic function on a connected open set has a zero set of Lebesgue measure zero.

For completeness, this follows locally by selecting a nonvanishing derivative of least order at each non-identically-zero point and applying the implicit function theorem to a lower-order derivative; a countable local cover reduces the zero set to countably many null hypersurface pieces.

Thus:

\[
\boxed{
\text{Positive-measure greedy ties on analytic rotation histories}
\Longrightarrow
\text{analytic identities on relevant history components}.
}
\]

This substantially narrows the search space.

A finite collection of isolated conic intersections cannot by itself generate positive-probability exact ties when the history law is absolutely continuous on the parameter domain.

A genuine obstruction must instead involve one or more of:

- identities along positive-measure sheets;
- atoms;
- singular history measures;
- lower-dimensional supported histories;
- or a decision rule producing discontinuity through persistent structural tie identities.

This conclusion is conditional on the analyticity and density assumptions stated here.

---

# 24. A useful distinction: exact finite moment matching versus global incidence matching

For any finite list of posterior states

\[
p^{(1)},\ldots,p^{(q)},
\]

one can preserve all corresponding one-step gains exactly with a finite-support likelihood measure.

This does not require algebraicity.

## Theorem 2.2E — Finite posterior test-set compression

Let \(\mu\) be an admissible likelihood measure on compact \(K\).

Given posterior points

\[
p^{(1)},\ldots,p^{(q)},
\]

there exists a finite-support probability measure \(\nu\) on \(K\) such that

\[
\int w\,d\nu=\int w\,d\mu
\]

and

\[
\int\Gamma(p^{(j)},w)\,d\nu(w)
=
\int\Gamma(p^{(j)},w)\,d\mu(w)
\]

for every \(j=1,\ldots,q\).

One may take

\[
\boxed{
|\operatorname{supp}\nu|\le m+q.
}
\]

### Proof

Define the continuous map

\[
H(w)=
\left(
w_1,\ldots,w_{m-1},
\Gamma(p^{(1)},w),\ldots,\Gamma(p^{(q)},w)
\right)
\]

with values in

\[
\mathbb R^{m-1+q}.
\]

Because \(K\) is compact, \(H(K)\) is compact.

The expectation

\[
y=\int H(w)\,d\mu(w)
\]

belongs to its convex hull.

To see this, finite simple approximations to \(H\) show that \(y\) belongs to the closure of its convex hull; the convex hull of a compact set in finite dimension is compact and hence closed.

Carathéodory's theorem gives points \(w^{(1)},\ldots,w^{(s)}\in K\) and nonnegative coefficients \(\lambda_j\) summing to one, with

\[
s\le(m-1+q)+1=m+q,
\]

such that

\[
y=\sum_{j=1}^s\lambda_j H(w^{(j)}).
\]

Set

\[
\nu=\sum_{j=1}^s\lambda_j\delta_{w^{(j)}}.
\]

The first \(m-1\) coordinates preserve likelihood normalization. The last coordinate is preserved automatically because

\[
\sum_xw_x=m.
\]

The remaining \(q\) coordinates preserve all specified gains. \(\square\)

For reference, the finite-dimensional Carathéodory reduction follows by starting with any finite convex representation having more than \(d+1\) points, choosing a nonzero affine dependence among them, and varying the coefficients along that dependence until one coefficient reaches zero. Iterating gives at most \(d+1\) points.

---

## 24.1. Simultaneous weak approximation and exact matching

One can strengthen the preceding theorem.

Choose continuous test functions

\[
h_1,h_2,\ldots
\]

whose linear span is dense in \(C(K)\).

At approximation stage \(d\), apply the theorem to the augmented vector

\[
H_d(w)=
\left(
w_1,\ldots,w_{m-1},
\Gamma(p^{(1)},w),\ldots,\Gamma(p^{(q)},w),
h_1(w),\ldots,h_d(w)
\right).
\]

The resulting measure \(\nu_d\) has at most

\[
m+q+d
\]

support points, preserves all specified gains exactly, and satisfies

\[
\nu_d\Rightarrow\mu.
\]

Thus

\[
\boxed{
\text{Finite exact tie constraints at fixed posterior points}
+
\text{weak approximation}
}
\]

are simultaneously feasible in the canonical likelihood-measure model.

The difficulty is that the posterior points themselves depend on the other approximated experiments.

This is where coupled incidence graphs enter.

---

# 25. A rigorous equality result for fixed finite decision-state constraints

The preceding moment-matching result implies a useful special case.

Suppose an experiment is never used before the final read in the policies under consideration, and its one-step gain is compared with other experiments only at finitely many posterior points

\[
p^{(1)},\ldots,p^{(q)}.
\]

Then that experiment may be replaced by a finite one preserving its gain exactly at every such point.

All final-step greedy ties involving that experiment remain intact.

The argument extends to any acyclic replacement ordering in which the posterior points at which an experiment must be matched are already fixed by previously discretized experiments, and later replacements do not alter them.

An explicit sufficient condition is:

1. There is an ordering \(i_1,\ldots,i_n\) of experiment replacements.
2. At step \(j\), the relevant comparison posterior set for \(i_j\) is finite.
3. These states depend only on experiments already fixed.
4. Later replacements do not change those states or invalidate the required comparisons.

Then the finite simultaneous moment-matching theorem can be applied inductively.

This explains why peeling-based arguments are natural in the low-budget cases.

It also isolates the actual additional difficulty in the presence of cyclic dependence: the moment-matching theorem is not a fixed-point theorem for mutually dependent posterior states.

---

# 26. Why the seven-line conic barrier does not establish strict separation

Let us formalize the logical structure.

Suppose Theorem 254 establishes something of the following form:

> A certain seven-line geometric configuration cannot be approximated within a specified algebraic incidence-preserving class.

Write

\[
\mathcal A_{\mathrm{alg}}
\]

for this class of approximations.

Let

\[
\mathcal A_{\mathrm{fin}}
\]

be all admissible finite-alphabet experiments.

Even if

\[
\mathcal A_{\mathrm{alg}}\subseteq\mathcal A_{\mathrm{fin}},
\]

a result of the form

\[
\mathcal P\notin\overline{\mathcal A_{\mathrm{alg}}}
\]

does not imply

\[
\mathcal P\notin\overline{\mathcal A_{\mathrm{fin}}}.
\]

Still less does it imply

\[
r(\mathcal P)
<
\inf_{\mathcal Q\in\mathcal A_{\mathrm{fin}}}r(\mathcal Q).
\]

There are at least four separate logical levels:

1. Exact algebraic configuration realization.
2. Exact real finite-support configuration realization.
3. Approximation of the greedy decision/value structure.
4. Approximation of the scalar greedy ratio.

Failure at level 1 does not establish failure at levels 2–4.

Even failure at level 3 for a particular channel does not automatically imply a gap between the global infima at level 4.

A different finite channel could have an even worse ratio.

Therefore, unless the actual Theorem 254 provides substantially stronger conclusions than its summary, it does not force

\[
R_c<R_{\mathrm{greedy}}.
\]

---

## 26.1. A simple model of the logical distinction

Consider the subset

\[
A=\mathbb Q^2
\]

of real configurations.

A point with coordinates

\[
(\tau,\tau^2),
\qquad \tau\notin\overline{\mathbb Q},
\]

has no exact realization using algebraic coordinates.

Nevertheless, rational points in \(\mathbb R^2\) approximate it arbitrarily closely.

Conversely, if exact preservation of a relation requires

\[
x=\tau
\]

and finite realizations are forbidden to use \(\tau\), no such exact realization exists.

Whether this matters depends on whether the functional being optimized:

- varies continuously with \(x\);
- has an adverse jump at \(x=\tau\);
- or is insensitive to \(x\) entirely.

Greedy ties fall into the second category in some examples, as demonstrated above.

Consequently, neither a simple density argument nor a simple transcendence obstruction resolves the greedy-ratio problem without analyzing the decision functional.

---

# 27. Why the \(1/4\) multi-cycle defect is not yet a ratio gap

Suppose a three-sheet incidence construction has the asserted property that every permitted local perturbation loses at least a fraction

\[
\alpha=\frac14
\]

of some incidence constraints.

There are three issues.

### 27.1. Constraint-count fraction is not probability mass

A quarter of the constraints can carry arbitrarily small probability.

If violated constraints occur on histories of total probability \(\eta\), the resulting value discrepancy may be only

\[
O(\eta\log m).
\]

The value \(\eta\) need not be bounded below by \(1/4\).

### 27.2. Broken ties need not select the favorable greedy action

If an adverse tied action is perturbed into the unique maximizer, the adversarial value is preserved rather than increased.

The orientation of each broken tie matters.

### 27.3. A local obstruction is not a global extremal bound

Even a uniform local value discrepancy around a particular continuous instance does not exclude unrelated finite-alphabet instances with equal or smaller ratios.

Thus a strict gap requires substantially stronger information.

---

## 27.4. Conditional quantitative separation lemma

Here is a precise way a retention defect could be upgraded.

Suppose a continuous experiment \(\mathcal P\) has adversarial greedy value \(G\) and optimal value \(O>0\).

Assume every admissible finite approximation \(\mathcal Q\) in some class has:

1. A collection of disjoint critical histories carrying total probability at least \(\alpha\).
2. At each critical history, the adverse continuous greedy choice is unavailable or strictly suboptimal in immediate gain.
3. Every remaining greedy choice improves continuation value by at least \(\gamma>0\).
4. All other contributions differ in total by at most \(\eta\).
5. The optimal value satisfies
   \[
   O(\mathcal Q)\le O+\eta.
   \]

Then

\[
G(\mathcal Q)\ge G+\alpha\gamma-\eta.
\]

Hence

\[
r(\mathcal Q)
\ge
\frac{G+\alpha\gamma-\eta}{O+\eta}.
\]

Subtracting \(G/O\),

\[
\boxed{
r(\mathcal Q)-r(\mathcal P)
\ge
\frac{
O\alpha\gamma-\eta(O+G)
}{
O(O+\eta)
}.
}
\]

In the ideal limit \(\eta\to0\),

\[
\liminf r(\mathcal Q)-r(\mathcal P)
\ge
\frac{\alpha\gamma}{O}.
\]

For \(\alpha=1/4\),

\[
\boxed{
\liminf r(\mathcal Q)-r(\mathcal P)
\ge
\frac{\gamma}{4O}.
}
\]

This is the quantitative bridge that the multi-cycle defect would need.

But its hypotheses are much stronger than a statement that a fraction of algebraic incidences cannot be retained.

To establish a global strict separation, the resulting lower bound must also cover all relevant finite-alphabet competitors, not only a local perturbation family.

---

# 28. Perturbation-with-tie-breaking: the exact linearized criterion

Consider a finite collection of critical histories indexed by \(s\).

Suppose an adverse greedy action \(a_s\) must beat or tie competitor \(j\).

Define the gain difference

\[
D_{sj}(\mathcal P)
=
G_{a_s}(p_s(\mathcal P))
-
G_j(p_s(\mathcal P)).
\]

At a tied continuous experiment \(\mathcal P_0\),

\[
D_{sj}(\mathcal P_0)=0.
\]

For a differentiable perturbation

\[
\mathcal P_t=\mathcal P_0+tV+o(t),
\]

one gets

\[
D_{sj}(\mathcal P_t)
=
t\,\mathcal L_{sj}(V)+o(t).
\]

To select all adverse greedy actions strictly, it suffices to find \(V\) satisfying

\[
\boxed{
\mathcal L_{sj}(V)>0
\quad\text{for every critical comparison}.
}
\]

The linear functional includes two terms:

\[
\begin{aligned}
\mathcal L_{sj}(V)
={}&
\left.
\frac d{dt}
\right|_{t=0}
\bigl[G_{a_s,t}(p_s)-G_{j,t}(p_s)\bigr]\\
&+
\bigl[
\nabla G_{a_s}(p_s)-\nabla G_j(p_s)
\bigr]\cdot\dot p_s.
\end{aligned}
\]

The second term cannot generally be ignored, because changing earlier experiments moves later posterior states.

---

## 28.1. Gordan's alternative

In a finite-dimensional admissible perturbation subspace, write the linearized inequalities as

\[
AV>0.
\]

Precisely one of the following is possible:

1. There exists \(V\) such that
   \[
   AV>0.
   \]
2. There exists a nonzero vector \(\lambda\ge0\) with
   \[
   A^\top\lambda=0.
   \]

A short proof is obtained by separating the linear subspace \(\operatorname{range}A\) from the open positive orthant when their intersection is empty. A separating functional must vanish on the subspace, and be nonnegative on the positive orthant, giving the required \(\lambda\).

Conversely, if both existed,

\[
0=\lambda^\top AV>0,
\]

a contradiction.

This provides a precise interpretation of a possible multi-cycle obstruction:

\[
\boxed{
\text{A positive dependence among tie-gradient constraints}
}
\]

is the first-order obstruction to simultaneously strictifying those adverse choices.

It is not yet an obstruction to:

- exact moment matching;
- nonlocal perturbations;
- second-order perturbations;
- modified finite channel structures;
- or approximation of the aggregate ratio without preserving every original decision.

---

# 29. A natural perturbation family: flagged erasure scaling

For a channel \(i\), define a perturbed experiment which, independently with probability \(\varepsilon_i\), outputs a target-independent erasure, and otherwise performs the original channel.

Then

\[
\boxed{
G_{i,\varepsilon_i}(p)
=
(1-\varepsilon_i)G_i(p).
}
\]

This equality holds for every posterior \(p\).

The row-ratio cap is maintained exactly.

Furthermore, conditional on observing a nonerased original outcome, its posterior update is unchanged, because the likelihood vector is multiplied by a scalar common to all targets.

For a fixed history containing no perturbative erasures, all already-observed posterior states remain unchanged.

At a tied state where

\[
G_i(p)=G_j(p)=g>0,
\]

the perturbed gain difference is

\[
G_{i,\varepsilon_i}(p)
-
G_{j,\varepsilon_j}(p)
=
g(\varepsilon_j-\varepsilon_i).
\]

Therefore, to favor \(i\) over \(j\), it suffices that

\[
\varepsilon_i<\varepsilon_j.
\]

This reduces simultaneous tie strictification to a directed graph ordering problem.

---

## Theorem 2.2F — Acyclic global adverse-priority graph implies approximation

Construct a directed graph on experiments with an edge

\[
i\to j
\]

whenever the selected adversarial greedy policy must favor \(i\) over tied action \(j\) at some positive-gain reachable history.

Assume:

1. The graph is acyclic.
2. Flagged erasure perturbations remain admissible.
3. The finite-horizon bounded-likelihood model applies.

Then the adversarial greedy value can be approximated by finite-alphabet experiments, with convergence of the optimal value as well.

### Proof

Because the graph is acyclic, choose distinct nonnegative ranks \(r_i\) satisfying

\[
i\to j\implies r_i<r_j.
\]

Set

\[
\varepsilon_i=t r_i
\]

for sufficiently small \(t>0\).

On histories with no erasures, the posterior state is identical to the original posterior for the same sequence of observations.

Every required positive-gain tie is strictly oriented in favor of the selected adverse action.

Every original strict comparison remains strict for sufficiently small \(t\), pointwise along each realized history.

The probability of any perturbative erasure over a horizon \(k\) is bounded by

\[
kt\max_i r_i,
\]

which tends to zero.

Couple the original and perturbed experiments. Along almost every original trajectory, the selected perturbed greedy policy agrees eventually with the chosen original adverse policy as \(t\to0\).

A zero-gain tie causes no information-value loss: if all remaining gains vanish at a posterior, every remaining experiment is uninformative on its support, so no subsequent observation can create positive information under conditional independence.

Because the horizon is finite and the information gains are bounded, dominated convergence gives convergence of the perturbed greedy values to the selected adverse value.

It remains to discretize the perturbed experiments.

For a fixed \(t\), accidental new ties between formerly unequal gains can be excluded almost surely by choosing \(t\) outside a null set.

Indeed, at each fixed posterior reached through a specified sequence of nonerasure outcomes, equality of two perturbed positive gains is an affine equation in \(t\) with at most one solution unless the two affine functions coincide identically. Distinct ranks rule out the latter when the gains are positive. The same argument applies to histories containing erasures, viewed as fixed erasure patterns with unchanged posterior on those steps.

Integrating over outcomes and summing over the finitely many action sequences and erasure patterns shows that for almost every sufficiently small \(t\), all positive-gain greedy ties occur on null sets.

Choose such a sequence \(t_n\downarrow0\).

For each \(t_n\), apply Theorem 2.2D to obtain a finite barycentric approximation with error at most \(1/n\) in both values.

A diagonal sequence provides the required approximation. \(\square\)

### Significance

This is a concrete bypass of exact algebraic incidence preservation for an entire class of tied instances.

It requires only a consistent global adverse-priority ordering and admissibility of flagged-erasure perturbations.

The result is not sufficient for cyclic adverse-priority graphs.

---

# 30. The minimal cyclic obstruction

Consider three experiments \(A,B,C\) and three critical posterior sheets requiring:

\[
A\succ B,
\qquad
B\succ C,
\qquad
C\succ A.
\]

Erasure scaling would require

\[
\varepsilon_A<\varepsilon_B,
\]

\[
\varepsilon_B<\varepsilon_C,
\]

and

\[
\varepsilon_C<\varepsilon_A.
\]

This is impossible.

The corresponding tie-gradient matrix can be written

\[
A=
\begin{pmatrix}
-1&1&0\\
0&-1&1\\
1&0&-1
\end{pmatrix}.
\]

The positive dependence is

\[
A^\top
\begin{pmatrix}
1\\1\\1
\end{pmatrix}=0.
\]

This is an exact first-order obstruction for the global erasure-scaling family.

However, allowing posterior-dependent gain perturbation functions can break such a cycle.

For example, one could seek perturbations satisfying

\[
\delta G_A(p_1)>\delta G_B(p_1),
\]

\[
\delta G_B(p_2)>\delta G_C(p_2),
\]

and

\[
\delta G_C(p_3)>\delta G_A(p_3).
\]

These inequalities are not logically inconsistent when \(p_1,p_2,p_3\) are distinct.

The remaining question is whether admissible likelihood perturbations have a sufficiently rich gain-function range.

This motivates the next result.

---

# 31. A non-algebraic interpolation theorem for information-gain perturbations

There is a useful positive result for distinct posterior points in the interior of the simplex.

It shows that finite collections of one-step gain perturbations are substantially less rigid than a global scaling model suggests.

## Theorem 2.2G — Linear independence of distinct interior gain test functions

Let

\[
p^{(1)},\ldots,p^{(q)}
\]

be distinct interior points of \(\Delta_m\), with \(m\ge2\).

Consider the functions of the positive likelihood vector

\[
w\longmapsto\Gamma(p^{(j)},w).
\]

On every nonempty open subset of the positive orthant, these functions are linearly independent modulo linear functions of \(w\).

That is, if

\[
\sum_{j=1}^q c_j\Gamma(p^{(j)},w)
=
a\cdot w
\]

on such an open set, then

\[
c_1=\cdots=c_q=0.
\]

### Proof

Recall

\[
\Gamma(p,w)
=
\sum_xp_xw_x\log w_x
-
(p\cdot w)\log(p\cdot w).
\]

For any distinct coordinates \(r\ne s\),

\[
\frac{\partial^2\Gamma}{\partial w_r\partial w_s}
=
-\frac{p_rp_s}{p\cdot w}.
\]

Taking mixed second derivatives of the hypothesized identity gives

\[
\sum_{j=1}^q
\frac{c_jp_r^{(j)}p_s^{(j)}}
{p^{(j)}\cdot w}
=0.
\]

Multiply by

\[
\prod_{j=1}^q(p^{(j)}\cdot w)
\]

to obtain the polynomial identity

\[
\sum_{j=1}^q
c_jp_r^{(j)}p_s^{(j)}
\prod_{\ell\ne j}
(p^{(\ell)}\cdot w)
=0.
\]

A polynomial vanishing on a nonempty open set vanishes identically.

Because the posterior vectors are distinct probability vectors, the linear forms

\[
p^{(j)}\cdot w
\]

are pairwise nonproportional.

Fix \(j\). Choose \(w\) on the hyperplane

\[
p^{(j)}\cdot w=0
\]

but outside all other hyperplanes.

Such a point exists because a real vector space cannot be covered by finitely many proper linear subspaces.

All terms except the \(j\)-th vanish, leaving

\[
c_jp_r^{(j)}p_s^{(j)}
\prod_{\ell\ne j}
(p^{(\ell)}\cdot w)=0.
\]

All factors after \(c_j\) are nonzero because the posterior is interior and the point was chosen outside the other hyperplanes.

Therefore

\[
c_j=0.
\]

This holds for every \(j\). \(\square\)

---

## 31.1. Restriction to normalized bounded likelihoods

The information integrand is positively homogeneous:

\[
\Gamma(p,tw)=t\Gamma(p,w)
\qquad(t>0).
\]

Hence the same independence holds modulo affine functions on any relatively open subset of

\[
\left\{w:\sum_xw_x=m\right\}
\]

whose coordinates are positive.

Indeed, an affine identity there extends by homogeneity to a linear identity on the corresponding open cone.

Therefore, for every \(L>1\), the lemma applies in the interior of the admissible row-ratio polytope.

---

## 31.2. Consequence: arbitrary signed gain interpolation at finitely many states

Let \(\mathcal M_0\) be the vector space of finitely supported signed measures \(\sigma\) on the interior of \(K\) satisfying

\[
\int d\sigma=0,
\qquad
\int w\,d\sigma=0.
\]

Define the linear map

\[
\mathcal T(\sigma)=
\left(
\int\Gamma(p^{(1)},w)\,d\sigma(w),
\ldots,
\int\Gamma(p^{(q)},w)\,d\sigma(w)
\right).
\]

Then

\[
\boxed{
\mathcal T(\mathcal M_0)=\mathbb R^q.
}
\]

### Proof

If the image were a proper subspace, some nonzero \(c\in\mathbb R^q\) would annihilate it.

Then the function

\[
H(w)=\sum_jc_j\Gamma(p^{(j)},w)
\]

would have zero integral against every finitely supported signed measure with vanishing affine moments.

This implies \(H\) is affine on the normalized likelihood domain.

To see this, choose an affine basis of likelihood vectors. Every other vector has a unique affine representation in that basis, and subtracting the corresponding signed combination of Dirac masses produces a zero-affine-moment measure. The annihilation condition forces \(H\) to obey that same affine representation.

This contradicts Theorem 2.2G. \(\square\)

---

# 32. What this interpolation result does and does not bypass

The result proves that, at finitely many distinct interior posterior points, the space of gain functions has no intrinsic seven-point linear dependence modulo likelihood normalization.

In particular:

\[
\boxed{
\text{Seven posterior points are not a universal barrier to signed likelihood-measure interpolation.}
}
\]

This is different from a conic incidence-preserving approximation theorem.

But it still does not complete the Theory B argument.

There are four remaining obstacles.

### 32.1. Positivity of the perturbed probability measures

A signed perturbation

\[
\mu+t\sigma
\]

need not remain nonnegative.

If \(\sigma\) has negative mass at previously unsupported likelihood vectors, no positive \(t\) is admissible.

The linear surjectivity theorem is therefore not automatically a local admissible perturbation theorem at an arbitrary singular experiment.

### 32.2. Moving posterior states

Changing an experiment changes the posterior states generated when that experiment is read earlier.

Gain interpolation at fixed \(p^{(j)}\) does not control these additional terms.

### 32.3. Continuum constraints

The theorem handles finite \(q\), not an entire family of posterior sheets simultaneously.

Approximation by a finite net requires quantitative control of the interpolation condition number and the margin between competing greedy gains.

### 32.4. Experiment subclass restrictions

The perturbation may leave the specified class of rotation orbits, conic curves, or \(\delta_0=0\) laws.

The full Theory B definitions are needed to determine whether the signed perturbation argument is admissible.

These are genuine gaps, not mere technical details.

---

# 33. A finite-precision diagnostic for seven-point gain interpolation

The following test investigates the distinction between seven scalar posterior gain constraints and more restrictive geometric incidence constraints.

It constructs seven distinct posterior points for \(m=3\), samples a family of admissible likelihood vectors, projects away the normalization constraints, and checks the numerical rank of the resulting gain-evaluation matrix.

```python
import numpy as np

rng = np.random.default_rng(2026)

m = 3
q = 7
n = 80

# Seven distinct interior posterior points.
angles = 2 * np.pi * np.arange(q) / q

u = np.array([1.0, -1.0, 0.0]) / np.sqrt(2)
v = np.array([1.0, 1.0, -2.0]) / np.sqrt(6)

P = np.array([
    np.ones(m) / m
    + 0.20 * (
        np.cos(t) * u
        + np.sin(t) * v
    )
    for t in angles
])

# Interior likelihood vectors.
W = rng.uniform(0.5, 1.5, size=(n, m))
W = m * W / W.sum(axis=1, keepdims=True)

assert np.all(P > 0)
assert np.all(W > 0)

# Normalization constraints for a signed perturbation:
# total mass and first m-1 coordinate moments.
C = np.vstack([
    np.ones(n),
    W[:, 0],
    W[:, 1],
])

def gamma(p, w):
    pw = w @ p
    return np.sum(
        (w * p[None, :]) * np.log(w),
        axis=1
    ) - pw * np.log(pw)

G = np.vstack([gamma(p, W) for p in P])

# Orthogonal projector onto the normalization-nullspace.
Proj = np.eye(n) - C.T @ np.linalg.solve(
    C @ C.T, C
)

H = G @ Proj
singular = np.linalg.svd(H, compute_uv=False)

print("singular values =", singular)
print("numerical rank =", np.linalg.matrix_rank(H))

# Example requested signed gain changes.
target = np.array([1, -1, 1, -1, 1, -1, 1],
                  dtype=float)

z = np.linalg.lstsq(H, target, rcond=None)[0]
sigma = Proj @ z

print("normalization residual =",
      np.max(np.abs(C @ sigma)))

print("gain interpolation residual =",
      np.max(np.abs(G @ sigma - target)))

print("signed perturbation L1 norm =",
      np.sum(np.abs(sigma)))
```

The exact theorem predicts that sufficiently rich likelihood support can achieve full rank seven.

The smallest singular value and the signed perturbation norm are important diagnostics: a formally full-rank interpolation may still be prohibitively ill-conditioned for a positivity-preserving approximation.

This numerical test does not test the specific conic incidence equations of Theorem 254, which have not been supplied.

---

# 34. A conditional local perturbation result with a positive reserve

The signed interpolation theorem becomes a genuine admissible perturbation result when the experiment has suitable positive support.

## Proposition 2.2H — Local gain controllability

Suppose an admissible finite experiment has support

\[
w_1,\ldots,w_n
\]

and positive masses

\[
\lambda_j>0.
\]

Let \(C\) encode the affine normalization constraints and let \(G\) be the \(q\times n\) gain-test matrix,

\[
G_{\ell j}=\Gamma(p^{(\ell)},w_j).
\]

Assume

\[
G|_{\ker C}:\ker C\to\mathbb R^q
\]

is surjective.

Then there is a constant \(\varepsilon_0>0\) such that every gain perturbation

\[
y\in\mathbb R^q,\qquad
\|y\|_\infty<\varepsilon_0
\]

is realized exactly by a nonnegative probability measure on the same support, preserving the likelihood normalization and the row-ratio cap.

### Proof

Choose a linear right inverse

\[
B:\mathbb R^q\to\ker C
\]

such that

\[
GB=I_q.
\]

Define

\[
\lambda'=\lambda+By.
\]

Then

\[
C\lambda'=C\lambda
\]

and

\[
G\lambda'=G\lambda+y.
\]

Let

\[
\lambda_{\min}=\min_j\lambda_j>0.
\]

If

\[
\|y\|_\infty<
\frac{\lambda_{\min}}{\|B\|_{\infty\to\infty}},
\]

then

\[
\|By\|_\infty<\lambda_{\min},
\]

so every coordinate of \(\lambda'\) remains positive.

The support is unchanged, hence the row-ratio cap is unchanged. \(\square\)

This supplies an exact, finite-dimensional controllability condition.

The unresolved problem is to construct such positive reserves while approximating a singular continuous channel and simultaneously controlling all the endogenous posterior constraints.

---

# 35. Implications for a seven-line conic construction

The constrained incidence geometry in Theorem 254 may still be essential if the allowed perturbation domain is restricted to the original conic sheets.

The interpolation theorem above uses likelihood support in a relatively open subset of the full likelihood polytope.

That distinction suggests splitting the Theory B problem into two versions.

### Version A: ambient likelihood-measure approximation

Finite tables are allowed to use arbitrary admissible real likelihood vectors in the row-ratio polytope.

In this version, the seven-line incidence obstruction is not automatically binding.

Additional likelihood atoms and signed gain interpolation may provide routes around it.

### Version B: orbit-preserving finite approximation

Every approximating table must arise from the same orbit family, the same conic, or a constrained subgroup discretization.

In this version, ambient-space perturbations may be illegal.

The seven-line obstruction may then be directly relevant.

The capsule describes finite tables as a subset of general likelihood measures but does not make the permitted approximation class precise enough to distinguish these two versions.

A proof of equality in Version A would not automatically resolve Version B, and a strict separation in Version B would not automatically establish one in Version A.

---

# 36. What would constitute a decisive \(k_{\mathrm{read}}=5\) counterexample

A genuine strict-gap construction needs more than a failure of local incidence preservation.

A complete candidate should specify:

1. \(m\), the prior \(\pi\), and the finite list of experiments.
2. Explicit continuous likelihood functions
   \[
   w_i(\theta).
   \]
3. The exact row-ratio bound.
4. The complete five-read optimal policy value.
5. The complete five-read adversarial greedy value.
6. A strict target ratio
   \[
   r_0=G/O.
   \]
7. A uniform lower bound
   \[
   r(\mathcal Q)\ge r_0+\varepsilon
   \]
   for every admissible finite table \(\mathcal Q\), or an extremal reduction theorem proving it suffices to check a rigorously characterized subclass.
8. A positive constant \(\varepsilon\) independent of the finite alphabet size.

The seven-line and multi-cycle phenomena might contribute to steps 5–7, but they do not supply those steps automatically.

I do not have a verified five-read example meeting these conditions.

---

# 37. Summary of the Theory B attack

The following statements have been established in the canonical likelihood-measure model:

| Result | Status |
|---|---|
| Finite barycentric approximation preserving normalization and likelihood-ratio cap | Proved |
| Uniform one-step gain error \(\le\eta\log L\) | Proved |
| Optimal finite-horizon value convergence | Proved |
| Greedy convergence under almost-sure unique choices | Proved |
| Greedy-value discontinuity under arbitrarily small total-variation perturbations | Explicit counterexample |
| Smooth circle-parameterized adverse-tie example | Constructed |
| Exact gain matching at finitely many fixed posteriors | Proved |
| Exact matching plus weak approximation | Proved |
| Acyclic adverse-priority graph approximation using flagged erasures | Proved under stated admissibility conditions |
| Signed gain interpolation at arbitrarily many distinct interior posterior points | Proved |
| Positive-support local gain perturbation criterion | Proved |
| Seven-line incidence obstruction implies global strict ratio gap | Not established |
| Multi-cycle \(1/4\) incidence defect implies uniform value gap | Not established |
| Unconditional \(R_c=R_{\mathrm{greedy}}\) for the requested Theory B cases | Not established |

The strongest defensible conclusion is

\[
\boxed{
\text{Neither the seven-line barrier nor the stated }1/4
\text{ defect, by itself, forces }R_c<R_{\mathrm{greedy}}.
}
\]

At the same time,

\[
\boxed{
\text{Weak likelihood approximation alone does not prove }
R_c=R_{\mathrm{greedy}}.
}
\]

The most promising remaining mathematical question is whether the admissible real finite-table perturbation space can resolve cyclic adverse-priority requirements while retaining positivity and controlling endogenous posterior motion.

---

# Part IV. Lean 4.36.0 formalization targets

The following are proposed Lean theorem declarations using Mathlib-style notation. They are target signatures, not claims of compiler-verified proofs. I have not run them against a Lean 4.36.0 installation.

The definitions deliberately separate:

- the circular isoperimetric kernel;
- the weighted posterior identity;
- the decision-theoretic reduction;
- axis label separation;
- the periodic Peano kernel;
- and the final Haar operator bound.

This modularization avoids introducing the false unqualified forms of the requested statements into the formal library.

---

# 38. Lean definitions and circular quantization targets

```lean
import Mathlib

noncomputable section

open Real MeasureTheory
open scoped BigOperators

namespace EMFloatFormer
namespace Capsule2

/-- Unnormalized sinc: sin x / x, with value 1 at zero. -/
def sincU (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin x / x

/-- Angular half-width of a b-bit uniform circular codebook. -/
def sectorHalfWidth (b : ℕ) : ℝ :=
  Real.pi / (2 : ℝ) ^ b

/-- Number of possible labels at b bits. -/
def codeCount (b : ℕ) : ℕ :=
  2 ^ b

/-- Normalized Haar integral on the circle. -/
def circleMean (f : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ t in (0 : ℝ)..(2 * Real.pi), f t

/-- Circular loss. -/
def circularLoss (estimate truth : ℝ) : ℝ :=
  1 - Real.cos (estimate - truth)

/-- Uniform codebook for n labels. -/
def uniformCodebook (n : ℕ) (i : Fin n) : ℝ :=
  2 * Real.pi * (i.val : ℝ) / (n : ℝ)
```

---

## 38.1. One-cell rearrangement

A convenient representation uses a subset of the principal angular interval.

```lean
/-- A centered arc maximizes the cosine integral
    among measurable sets of a prescribed angular measure. -/
theorem cosine_set_integral_le_centered_arc
    (E : Set ℝ)
    (hE : MeasurableSet E)
    (hsub : E ⊆ Set.Icc (-Real.pi) Real.pi)
    (a : ℝ)
    (ha0 : 0 ≤ a)
    (ha1 : a ≤ 2 * Real.pi)
    (hmeas : volume E = ENNReal.ofReal a) :
    (∫ t in E, Real.cos t ∂volume)
      ≤ 2 * Real.sin (a / 2) := by
  sorry
```

This is the core one-cell isoperimetric result.

---

## 38.2. Jensen sector inequality

```lean
/-- Equal sector lengths optimize the total cosine score. -/
theorem sector_sine_sum_le
    (n : ℕ)
    (hn : 0 < n)
    (a : Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i)
    (ha1 : ∀ i, a i ≤ 2 * Real.pi)
    (hsum : ∑ i, a i = 2 * Real.pi) :
    ∑ i, Real.sin (a i / 2)
      ≤ (n : ℝ) * Real.sin (Real.pi / (n : ℝ)) := by
  sorry
```

---

## 38.3. Decoder score maximum

```lean
/-- Best cosine score available from a finite codebook. -/
def bestCosScore
    {n : ℕ}
    [NeZero n]
    (α : Fin n → ℝ)
    (t : ℝ) : ℝ :=
  Finset.univ.sup'
    Finset.univ_nonempty
    (fun i => Real.cos (t - α i))
```

The sharp normalized score inequality is then:

```lean
/-- Sharp finite-codebook circular Voronoi bound. -/
theorem circle_voronoi_score_le
    (n : ℕ)
    [NeZero n]
    (α : Fin n → ℝ) :
    circleMean (bestCosScore α)
      ≤ sincU (Real.pi / (n : ℝ)) := by
  sorry

/-- An equally spaced codebook attains the bound. -/
theorem uniform_codebook_score_eq
    (n : ℕ)
    [NeZero n] :
    circleMean (bestCosScore (uniformCodebook n))
      = sincU (Real.pi / (n : ℝ)) := by
  sorry
```

A direct arbitrary-sector-encoder formulation is:

```lean
/-- Any measurable n-label encoder with any decoder
    has circular loss at least the Voronoi floor. -/
theorem circle_encoder_loss_floor
    (n : ℕ)
    [NeZero n]
    (enc : ℝ → Fin n)
    (henc : Measurable enc)
    (dec : Fin n → ℝ) :
    1 - sincU (Real.pi / (n : ℝ))
      ≤ circleMean
          (fun t => circularLoss (dec (enc t)) t) := by
  sorry
```

---

# 39. Lean posterior-weighted symmetry interface

A useful intermediate abstraction is to formalize the reduced posterior objective separately from the conditional-expectation derivation.

```lean
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Weighted Haar identity for posterior phase and magnitude. -/
def WeightedHaarPhase
    (μ : Measure Ω)
    (R ψ : Ω → ℝ)
    (ρ : ℝ) : Prop :=
  ∀ h : ℝ → ℝ,
    Continuous h →
    Function.Periodic h (2 * Real.pi) →
    (∫ ω, R ω * h (ψ ω) ∂μ) =
      ρ * circleMean h

/-- Posterior-reduced risk of a finite encoder and decoder. -/
def posteriorCircularRisk
    {n : ℕ}
    (μ : Measure Ω)
    (R ψ : Ω → ℝ)
    (enc : Ω → Fin n)
    (dec : Fin n → ℝ) : ℝ :=
  1 - ∫ ω,
    R ω * Real.cos (dec (enc ω) - ψ ω) ∂μ
```

The sharp bound:

```lean
/-- Sharp AWGN-plus-quantization floor, conditional on the
    posterior weighted-Haar identity. -/
theorem posterior_circular_risk_floor
    (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (n : ℕ)
    [NeZero n]
    (R ψ : Ω → ℝ)
    (ρ : ℝ)
    (hR : Measurable R)
    (hψ : Measurable ψ)
    (hR0 : ∀ ω, 0 ≤ R ω)
    (hR1 : ∀ ω, R ω ≤ 1)
    (hρ : 0 ≤ ρ)
    (hhaar : WeightedHaarPhase μ R ψ ρ)
    (enc : Ω → Fin n)
    (henc : Measurable enc)
    (dec : Fin n → ℝ) :
    1 - ρ * sincU (Real.pi / (n : ℝ))
      ≤ posteriorCircularRisk μ R ψ enc dec := by
  sorry
```

The bit-specialized theorem:

```lean
theorem posterior_bbit_risk_floor
    (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (b : ℕ)
    (hb : 1 ≤ b)
    (R ψ : Ω → ℝ)
    (ρ : ℝ)
    (hR : Measurable R)
    (hψ : Measurable ψ)
    (hR0 : ∀ ω, 0 ≤ R ω)
    (hR1 : ∀ ω, R ω ≤ 1)
    (hρ : 0 ≤ ρ)
    (hhaar : WeightedHaarPhase μ R ψ ρ)
    (enc : Ω → Fin (2 ^ b))
    (henc : Measurable enc)
    (dec : Fin (2 ^ b) → ℝ) :
    1 - ρ * sincU (sectorHalfWidth b)
      ≤ posteriorCircularRisk μ R ψ enc dec := by
  sorry
```

The exact attainability target:

```lean
theorem posterior_circular_risk_attained
    (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (n : ℕ)
    [NeZero n]
    (R ψ : Ω → ℝ)
    (ρ : ℝ)
    (hR : Measurable R)
    (hψ : Measurable ψ)
    (hR0 : ∀ ω, 0 ≤ R ω)
    (hR1 : ∀ ω, R ω ≤ 1)
    (hρ : 0 ≤ ρ)
    (hhaar : WeightedHaarPhase μ R ψ ρ) :
    ∃ enc : Ω → Fin n,
      Measurable enc ∧
      posteriorCircularRisk μ R ψ enc
        (uniformCodebook n)
        = 1 - ρ * sincU (Real.pi / (n : ℝ)) := by
  sorry
```

---

# 40. Lean decision-theoretic reduction interface

For the reduction from conditional phase to the posterior-reduced objective, it is convenient to express the posterior moment using its real and imaginary parts.

The following interface states the defining integration identity only for observation-measurable test functions.

```lean
variable {Z : Type*} [MeasurableSpace Z]

/-- Posterior first-moment identity tested against
    bounded measurable functions of the observation. -/
def IsCircularPosterior
    (μ : Measure Ω)
    (obs : Ω → Z)
    (truth : Ω → ℝ)
    (R ψ : Z → ℝ) : Prop :=
  ∀ h : Z → ℝ,
    Measurable h →
    (∀ z, |h z| ≤ 1) →
    ((∫ ω, h (obs ω) * Real.cos (truth ω) ∂μ) =
      ∫ ω, h (obs ω) *
        (R (obs ω) * Real.cos (ψ (obs ω))) ∂μ) ∧
    ((∫ ω, h (obs ω) * Real.sin (truth ω) ∂μ) =
      ∫ ω, h (obs ω) *
        (R (obs ω) * Real.sin (ψ (obs ω))) ∂μ)
```

Then:

```lean
theorem circular_loss_eq_posterior_risk
    (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (obs : Ω → Z)
    (truth : Ω → ℝ)
    (R ψ : Z → ℝ)
    (hobs : Measurable obs)
    (htruth : Measurable truth)
    (hR : Measurable R)
    (hψ : Measurable ψ)
    (hR0 : ∀ z, 0 ≤ R z)
    (hR1 : ∀ z, R z ≤ 1)
    (hpost : IsCircularPosterior μ obs truth R ψ)
    (n : ℕ)
    (enc : Z → Fin n)
    (henc : Measurable enc)
    (dec : Fin n → ℝ) :
    (∫ ω,
      circularLoss (dec (enc (obs ω))) (truth ω) ∂μ)
      =
    posteriorCircularRisk μ
      (R ∘ obs) (ψ ∘ obs) (enc ∘ obs) dec := by
  sorry
```

This avoids a premature dependency on the precise conditional expectation API when proving the core quantization inequality.

---

# 41. Lean sharp excess constants

```lean
/-- Sharp lower bound on the sinc deficit
    over the interval relevant to b ≥ 1. -/
theorem sinc_deficit_lower_sharp
    (x : ℝ)
    (hx : 0 ≤ x)
    (hx' : x ≤ Real.pi / 2) :
    (4 / Real.pi ^ 2) *
        (1 - 2 / Real.pi) * x ^ 2
      ≤ 1 - sincU x := by
  sorry

/-- Sharp quadratic upper constant. -/
theorem sinc_deficit_upper_sharp
    (x : ℝ)
    (hx : 0 ≤ x)
    (hx' : x ≤ Real.pi / 2) :
    1 - sincU x ≤ x ^ 2 / 6 := by
  sorry

/-- Uniform sharp bit-budget sandwich. -/
theorem bbit_excess_quantization_bounds
    (b : ℕ)
    (hb : 1 ≤ b)
    (ρ : ℝ)
    (hρ : 0 ≤ ρ) :
    (4 - 8 / Real.pi) * ρ / (2 : ℝ) ^ (2 * b)
      ≤ ρ * (1 - sincU (sectorHalfWidth b))
    ∧
    ρ * (1 - sincU (sectorHalfWidth b))
      ≤ (Real.pi ^ 2 / 6) *
          ρ / (2 : ℝ) ^ (2 * b) := by
  sorry
```

Higher-order error target:

```lean
theorem sinc_deficit_taylor_remainder
    (x : ℝ)
    (hx : 0 ≤ x)
    (hx' : x ≤ Real.pi / 2) :
    0 ≤
      (1 - sincU x) -
        (x ^ 2 / 6 - x ^ 4 / 120)
    ∧
      (1 - sincU x) -
        (x ^ 2 / 6 - x ^ 4 / 120)
        ≤ x ^ 6 / 5040 := by
  sorry
```

---

# 42. Lean axis-drift signatures

The cleanest general formulation uses existence of a witnessing rotation instead of a supremum, avoiding unnecessary boundedness obligations.

```lean
section AxisDrift

variable {X A E : Type*}
variable [NormedAddCommGroup E]

/-- Separated label embeddings have a universal drift witness
    whenever an orbit changes the encoded label. -/
theorem axis_drift_of_label_crossing
    (rot : ℝ → X → X)
    (Q : X → A)
    (v : A → E)
    (x : X)
    (c : ℝ)
    (hc : 0 < c)
    (hsep : ∀ a b : A, a ≠ b → c ≤ ‖v a - v b‖)
    (hcross : ∃ θ : ℝ, Q (rot θ x) ≠ Q x) :
    ∃ θ : ℝ,
      c ≤ ‖v (Q (rot θ x)) - v (Q x)‖ := by
  sorry

end AxisDrift
```

One-hot embeddings:

```lean
def oneHot {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  fun j => if i = j then 1 else 0

theorem one_hot_dist_eq_one
    (n : ℕ)
    (i j : Fin n)
    (hij : i ≠ j) :
    ‖oneHot i - oneHot j‖ = 1 := by
  sorry
```

Real-axis numerical quantizer:

```lean
/-- A coordinate approximation has large drift
    between the starting point and some orbit endpoint. -/
theorem axis_rounding_drift_witness
    (Q : ℝ → ℝ)
    (r x η : ℝ)
    (hr : 0 ≤ r)
    (hx : |x| ≤ r)
    (hη : 0 ≤ η)
    (hQ : ∀ y : ℝ, |y| ≤ r → |Q y - y| ≤ η) :
    ∃ y : ℝ,
      (y = r ∨ y = -r) ∧
      r + |x| - 2 * η ≤ |Q y - Q x| := by
  sorry
```

Complex rotation version:

```lean
def phaseRotate (θ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I) * z

theorem complex_axis_rounding_drift
    (Q : ℝ → ℝ)
    (z : ℂ)
    (η : ℝ)
    (hη : 0 ≤ η)
    (hQ : ∀ y : ℝ, |y| ≤ ‖z‖ → |Q y - y| ≤ η) :
    ∃ θ : ℝ,
      ‖z‖ + |z.re| - 2 * η
        ≤ |Q (phaseRotate θ z).re - Q z.re| := by
  sorry

theorem complex_axis_uniform_drift
    (Q : ℝ → ℝ)
    (z : ℂ)
    (r₀ η : ℝ)
    (hr₀ : 0 < r₀)
    (hz : r₀ ≤ ‖z‖)
    (hη : 0 ≤ η)
    (hsmall : η ≤ r₀ / 4)
    (hQ : ∀ y : ℝ, |y| ≤ ‖z‖ → |Q y - y| ≤ η) :
    ∃ θ : ℝ,
      r₀ / 2 ≤
        |Q (phaseRotate θ z).re - Q z.re| := by
  sorry
```

Invariant quotient postprocessing:

```lean
theorem invariant_quantized_feature
    {X Y A : Type*}
    (rot : ℝ → X → X)
    (φ : X → Y)
    (Q : Y → A)
    (hinv : ∀ θ x, φ (rot θ x) = φ x) :
    ∀ θ x, Q (φ (rot θ x)) = Q (φ x) := by
  intro θ x
  rw [hinv θ x]
```

---

# 43. Lean Haar averaging definitions

```lean
/-- Cyclic subgroup average at starting phase θ. -/
def cyclicMean
    (M : ℕ)
    (f : ℝ → ℝ)
    (θ : ℝ) : ℝ :=
  (1 / (M : ℝ)) *
    ∑ k ∈ Finset.range M,
      f (θ + 2 * Real.pi * (k : ℝ) / (M : ℝ))

/-- Derivative-Lipschitz C^{1,1} hypothesis. -/
def HasLipDerivative
    (f : ℝ → ℝ)
    (L : ℝ) : Prop :=
  0 ≤ L ∧
  ContDiff ℝ 1 f ∧
  ∀ x y : ℝ,
    |deriv f x - deriv f y| ≤ L * |x - y|

/-- The ordinary periodic Peano kernel. -/
def peanoKernel (h t : ℝ) : ℝ :=
  t * (h - t) / (2 * h)

/-- The median-centered sharp periodic Peano kernel. -/
def centeredPeanoKernel (h t : ℝ) : ℝ :=
  peanoKernel h t - 3 * h / 32
```

---

## 43.1. Kernel normalization targets

```lean
theorem centered_peano_kernel_integral_abs
    (h : ℝ)
    (hh : 0 < h) :
    (∫ t in (0 : ℝ)..h,
        |centeredPeanoKernel h t|)
      = h ^ 2 / 32 := by
  sorry
```

A dimensionless companion theorem:

```lean
theorem centered_peano_unit_integral_abs :
    (∫ x in (0 : ℝ)..1,
      |x * (1 - x) / 2 - 3 / 32|)
      = 1 / 32 := by
  sorry
```

---

## 43.2. Smooth Peano identity

Start from a twice continuously differentiable theorem before extending to \(C^{1,1}\).

```lean
theorem periodic_peano_identity_C2
    (f : ℝ → ℝ)
    (h : ℝ)
    (hh : 0 < h)
    (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f h) :
    f 0 - (1 / h) * (∫ t in (0 : ℝ)..h, f t)
      =
    (∫ t in (0 : ℝ)..h,
      centeredPeanoKernel h t *
        deriv (deriv f) t) := by
  sorry
```

The sharp smooth estimate:

```lean
theorem periodic_mean_error_C2
    (f : ℝ → ℝ)
    (h L : ℝ)
    (hh : 0 < h)
    (hL : 0 ≤ L)
    (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f h)
    (hbound : ∀ t : ℝ,
      |deriv (deriv f) t| ≤ L) :
    |f 0 - (1 / h) *
        (∫ t in (0 : ℝ)..h, f t)|
      ≤ L * h ^ 2 / 32 := by
  sorry
```

---

# 44. Lean \(C^{1,1}\) sharp periodic mean theorem

```lean
theorem periodic_mean_error_C11
    (f : ℝ → ℝ)
    (h L : ℝ)
    (hh : 0 < h)
    (hf : HasLipDerivative f L)
    (hper : Function.Periodic f h) :
    |f 0 - (1 / h) *
        (∫ t in (0 : ℝ)..h, f t)|
      ≤ L * h ^ 2 / 32 := by
  sorry
```

A translated version:

```lean
theorem periodic_mean_error_C11_shift
    (f : ℝ → ℝ)
    (h L θ : ℝ)
    (hh : 0 < h)
    (hf : HasLipDerivative f L)
    (hper : Function.Periodic f h) :
    |f θ - (1 / h) *
        (∫ t in (0 : ℝ)..h, f t)|
      ≤ L * h ^ 2 / 32 := by
  sorry
```

There are two natural formalization routes for the extension:

1. Prove the Peano identity with an almost-everywhere second derivative of a Lipschitz first derivative.
2. Approximate by smooth periodic convolutions preserving the derivative-Lipschitz bound.

The first route follows the mathematical proof more directly; the second can avoid some delicate integration-by-parts interfaces if a suitable smoothing library is available.

---

# 45. Lean cyclic subgroup reduction lemmas

```lean
theorem cyclicMean_periodic
    (M : ℕ)
    (hM : 0 < M)
    (f : ℝ → ℝ)
    (hper : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic
      (cyclicMean M f)
      (2 * Real.pi / (M : ℝ)) := by
  sorry

theorem cyclicMean_hasLipDerivative
    (M : ℕ)
    (hM : 0 < M)
    (f : ℝ → ℝ)
    (L : ℝ)
    (hf : HasLipDerivative f L) :
    HasLipDerivative (cyclicMean M f) L := by
  sorry

theorem cyclicMean_cell_mean_eq_circleMean
    (M : ℕ)
    (hM : 0 < M)
    (f : ℝ → ℝ)
    (hf : Continuous f) :
    (1 / (2 * Real.pi / (M : ℝ))) *
      (∫ t in (0 : ℝ)..(2 * Real.pi / (M : ℝ)),
        cyclicMean M f t)
      = circleMean f := by
  sorry
```

---

# 46. Lean main sharp Haar theorem

```lean
/-- Sharp C^{1,1} Haar discretization inequality. -/
theorem cyclic_haar_error_sharp
    (M : ℕ)
    (hM : 2 ≤ M)
    (f : ℝ → ℝ)
    (L : ℝ)
    (hf : HasLipDerivative f L)
    (hper : Function.Periodic f (2 * Real.pi))
    (θ : ℝ) :
    |cyclicMean M f θ - circleMean f|
      ≤ Real.pi ^ 2 * L / (8 * (M : ℝ) ^ 2) := by
  sorry
```

Sharpness by existence of an extremizer:

```lean
theorem cyclic_haar_error_constant_attained
    (M : ℕ)
    (hM : 2 ≤ M)
    (L : ℝ)
    (hL : 0 ≤ L) :
    ∃ f : ℝ → ℝ,
      HasLipDerivative f L ∧
      Function.Periodic f (2 * Real.pi) ∧
      |cyclicMean M f 0 - circleMean f|
        = Real.pi ^ 2 * L /
            (8 * (M : ℝ) ^ 2) := by
  sorry
```

This declaration is stronger and more useful than a generic asymptotic statement.

It encodes the exact constant and attainability.

---

# 47. Lean vector-valued uniform action target

```lean
def cyclicMeanVec
    {d : ℕ}
    (M : ℕ)
    (f : ℝ → Fin d → ℝ)
    (θ : ℝ) : Fin d → ℝ :=
  fun i => cyclicMean M (fun t => f t i) θ

def circleMeanVec
    {d : ℕ}
    (f : ℝ → Fin d → ℝ) : Fin d → ℝ :=
  fun i => circleMean (fun t => f t i)
```

```lean
theorem cyclic_haar_error_uniform_vector
    {U : Type*}
    (d M : ℕ)
    (hM : 2 ≤ M)
    (F : U → ℝ → Fin d → ℝ)
    (L : ℝ)
    (hL : 0 ≤ L)
    (hf : ∀ u i,
      HasLipDerivative (fun t => F u t i) L)
    (hper : ∀ u i,
      Function.Periodic
        (fun t => F u t i)
        (2 * Real.pi)) :
    ∀ u θ,
      ‖cyclicMeanVec M (F u) θ -
        circleMeanVec (F u)‖
        ≤ Real.pi ^ 2 * L /
            (8 * (M : ℝ) ^ 2) := by
  sorry
```

The finite product norm is the supremum norm, matching the requested \(\ell^\infty\) formulation.

Using universal quantification over \(u,\theta\) rather than an explicit `sSup` avoids additional nonemptiness and boundedness bookkeeping.

---

# 48. Lean tolerance transfer theorem

```lean
theorem cyclic_haar_error_le_tolerance
    (M : ℕ)
    (hM : 2 ≤ M)
    (f : ℝ → ℝ)
    (L δ : ℝ)
    (hδ : 0 < δ)
    (hf : HasLipDerivative f L)
    (hper : Function.Periodic f (2 * Real.pi))
    (hsize :
      Real.pi / (2 * Real.sqrt 2) *
        Real.sqrt (L / δ)
        ≤ (M : ℝ))
    (θ : ℝ) :
    |cyclicMean M f θ - circleMean f| ≤ δ := by
  sorry
```

An arithmetic version avoiding radicals:

```lean
theorem cyclic_haar_error_le_tolerance_sq
    (M : ℕ)
    (hM : 2 ≤ M)
    (f : ℝ → ℝ)
    (L δ : ℝ)
    (hδ : 0 < δ)
    (hf : HasLipDerivative f L)
    (hper : Function.Periodic f (2 * Real.pi))
    (hsize :
      Real.pi ^ 2 * L
        ≤ 8 * (M : ℝ) ^ 2 * δ)
    (θ : ℝ) :
    |cyclicMean M f θ - circleMean f| ≤ δ := by
  sorry
```

Close the namespace and noncomputable section:

```lean
end Capsule2
end EMFloatFormer

end
```

---

# Part V. Recommended corrected capsule statements

## Corrected Target Lemma 2.1

Let \(N=2^b\), \(b\ge1\), and let

\[
A(Z)=\mathbb E[e^{i\Phi}\mid Z]=Re^{i\Psi}.
\]

Suppose

\[
\mathbb E[R h(\Psi)]
=
\frac{\rho}{2\pi}
\int_0^{2\pi}h(t)\,dt
\]

for every bounded measurable periodic \(h\), where

\[
\rho=\mathbb E[R].
\]

Then

\[
\boxed{
\inf_{\mathrm{Enc},\mathrm{Dec}}
\mathbb E[1-\cos(\widehat\Phi-\Phi)]
=
1-\rho\operatorname{sinc}\left(\frac{\pi}{2^b}\right).
}
\]

If \(A\) is invariant under global carrier rotation, the optimum is achieved by an invariant quotient encoder.

The sharp excess bounds are

\[
\boxed{
\left(4-\frac8\pi\right)\rho\,2^{-2b}
\le
\mathcal E_b^*-(1-\rho)
\le
\frac{\pi^2}{6}\rho\,2^{-2b}.
}
\]

For any quantizer with label embedding of minimum separation \(d_{\min}\), an orbit label crossing implies drift at least \(d_{\min}\).

For one-hot labels,

\[
\boxed{c_{\mathrm{ax}}=1.}
\]

For a numerical Cartesian quantizer of coordinatewise error \(\eta\), an orbit of radius \(r\) satisfies

\[
\boxed{
D_{\mathrm{ax}}\ge r-2\eta
}
\]

using one axis, and

\[
\boxed{
D_{\mathrm{ax}}
\ge
\left(1+\frac1{\sqrt2}\right)r-2\eta
}
\]

using both axes.

---

## Corrected Target Lemma 2.2(1)

Let \(F(u;\theta)\) be \(2\pi\)-periodic and uniformly \(C^{1,1}\) in \(\theta\), with derivative-Lipschitz constant \(L_{\mathrm{lip}}\) in the output supremum norm.

Then

\[
\boxed{
\sup_{u,\theta}
\|
(\Pi_{V_{C_M}^\perp}
-
\Pi_{V_{U(1)}^\perp})
F(u)(\theta)
\|_\infty
\le
\frac{\pi^2}{8M^2}L_{\mathrm{lip}}.
}
\]

The constant \(\pi^2/8\) is sharp.

The Fourier formulation is

\[
\boxed{
\|(A_M-A)f\|_\infty
\le
\sum_{j\in\mathbb Z\setminus\{0\}}
|\widehat f_{jM}|
\le
\frac{\pi^2L_{\mathrm{lip}}}{3M^2}.
}
\]

For real-valued \(f\), the first sum is

\[
2\sum_{j\ge1}|\widehat f_{jM}|.
\]

The sharp sufficient tolerance threshold is

\[
\boxed{
M\ge
\max\left\{
2,
\left\lceil
\frac{\pi}{2\sqrt2}
\sqrt{\frac{L_{\mathrm{lip}}}{\delta_{\mathrm{tol}}}}
\right\rceil
\right\}.
}
\]

---

## Current status of Target Lemma 2.2(2)

The rigorous conclusion of this attack is not an unconditional resolution of the dichotomy.

The analysis establishes that:

- algebraic incidence preservation is stronger than scalar greedy-value preservation;
- ordinary weak approximation fails in the presence of adversarial ties;
- finite exact moment matching bypasses algebraicity at fixed posterior states;
- acyclic adverse greedy priorities can be handled by admissible flagged-erasure perturbations in the canonical model;
- distinct interior posterior points admit unrestricted signed information-gain interpolation, regardless of whether there are seven or more points;
- positivity, endogenous posterior motion, continuum sheet constraints, and the precise admissible perturbation class remain decisive.

Accordingly,

\[
\boxed{
R_c\le R_{\mathrm{greedy}}
}
\]

is established by inclusion, but neither

\[
\boxed{R_c=R_{\mathrm{greedy}}}
\]

nor

\[
\boxed{R_c<R_{\mathrm{greedy}}}
\]

has been established here for the full requested high-budget Theory B class.

The seven-line barrier remains a potentially important obstruction to a particular incidence-preserving proof strategy. It is not, on the supplied information, a proof of a strict information-theoretic discretization gap.
