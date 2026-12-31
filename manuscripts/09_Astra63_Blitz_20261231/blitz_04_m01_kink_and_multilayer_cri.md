# M01 v2.0 Open Frontier: Deterministic Conic Kink Gap & Multi-Layer Superposition CRI

> **Model**: `gpt-6.3-astra` | **Effort**: `max` (async `background=True`) | **Status**: `incomplete` | **Response ID**: `resp_03f35cce756acbf4006b365a282e3487d2bff22debd274a833` | **Elapsed**: `1023.69s` | **Usage**: `{"input_tokens": 7185, "input_tokens_details": {"cache_write_tokens": 0, "cache_write_tokens_details": {"ttl_12h_tokens": 0, "ttl_30m_tokens": 0}, "cached_tokens": 7058}, "output_tokens": 48000, "output_tokens_details": {"reasoning_tokens": 40655}, "total_tokens": 55185}`

---

# M01 v2.1 — Resolution of the two mathematical frontiers

## Executive verdict

| Frontier | Classification | Result |
|---|---|---|
| **A — Deterministic conic kink gap** | **`PROVED_EXACT`** | The deterministic gap is identically zero. In fact, the result holds for a larger class than \(C^{1,1}\): continuity plus the vector-valued Taylor remainder bound suffices. |
| **B(i) — Depth-3 causal localization** | **`PROVED_EXACT`** | A coupled, fixed-activation-region ReLU-LoRA recovery theorem, including both within-layer LoRA Hessians and cross-layer Hessians. There is also a separate recovery certificate for the actual nonconvex network. |
| **B(ii) — Superposition identifiability** | **`PROVED_EXACT`** | An exact restricted block-coherence criterion for competing sparse supports, an exact conditional feasibility criterion for the nonlinear network, and an exact characterization of identifiable quotient supports. |
| **Strict CRI as an iff criterion** | **`EXPLICIT_COUNTEREXAMPLE`** | Strict CRI is not necessary for unique group-\(\ell_1/\ell_2\) recovery in general. The boundary \(\rho_{\mathrm{CRI}}=1\) requires a separate exposed-face test. |
| **Existence of a unique finest superposition quotient** | **`EXPLICIT_COUNTEREXAMPLE`** | Such a quotient need not exist. There is, however, an exact necessary-and-sufficient condition for its existence. |

The decisive result is Frontier A:

\[
\boxed{
v_{*,\mathrm{det}}^{\mathcal K}
=
v_{*,\mathrm{rand}}^{\mathcal K}
=
v_{*,\mathrm{low}}^{\mathcal K}.
}
\]

Consequently, **the search for a deterministic \(C^{1,1}\) counterexample to the Track 1B lower bound can be terminated** under the stated Taylor-envelope model.

The proof uses a continuous best-response fixed point, not a convexification of the deterministic edit space.

**Verification boundary:** The proofs below are mathematical proofs. I provide Lean theorem signatures in §6, but I have not executed Lean, the repository, or the numerical fixtures. In particular, I do not represent these extensions as already kernel-checked. The supplied acceptance matrix also distinguishes its static Lean audit from an executed kernel build.

---

# 1. FRONTIER A — Deterministic conic kink collapse

## Theorem 1C — Continuous Taylor-envelope minimax equality

**Classification: `PROVED_EXACT`.**

Work in the whitened coordinates of Track 1. Write

\[
X=\mathbb R^{p_{\mathrm{dim}}},
\qquad
Y=\mathbb R^m,
\qquad
B_R=\{u\in X:\|u\|_2\le R\},
\]

and let

\[
A(u)=F_0+Ju,
\qquad
g(r)=\frac{L_{\mathrm{lip}}}{2}r^2.
\]

Assume that \(T_{\mathcal K}\subseteq Y\) is nonempty, closed and convex.

The following two properties of \(\mathcal H_{W,\widehat D}\) suffice:

1. Every \(F\in\mathcal H_{W,\widehat D}\) is continuous on \(B_R\) and satisfies

   \[
   \boxed{\|F(u)-A(u)\|_2\le g(\|u\|_2).}
   \tag{1}
   \]

2. For every unit \(n\in Y\), the aligned quadratic

   \[
   F_n(u)=F_0+Ju+\frac{L_{\mathrm{lip}}}{2}\|u\|_2^2n
   \tag{2}
   \]

   belongs to \(\mathcal H_{W,\widehat D}\).

Both properties hold for the standard vector-valued \(C^{1,1}(L_{\mathrm{lip}})\) jet class in whitened Euclidean coordinates.

Define the support function

\[
\sigma_{T_{\mathcal K}}(n)
=
\sup_{t\in T_{\mathcal K}}\langle n,t\rangle
\]

and the unit supporting-normal domain

\[
\mathcal Z_{\mathcal K}^{1}
=
\{n:\|n\|_2=1,\ \sigma_{T_{\mathcal K}}(n)<+\infty\}.
\]

For a translated cone, this is precisely the appropriately oriented unit polar cone.

Put

\[
\Phi_R(s)
=
\max_{0\le r\le R}
\left(sr-\frac{L_{\mathrm{lip}}}{2}r^2\right).
\]

In particular,

\[
\Phi_R(s)=
\begin{cases}
s^2/(2L_{\mathrm{lip}}),
& L_{\mathrm{lip}}>0,\ s\le L_{\mathrm{lip}}R,\\[2mm]
Rs-L_{\mathrm{lip}}R^2/2,
& L_{\mathrm{lip}}>0,\ s>L_{\mathrm{lip}}R,\\[2mm]
Rs,&L_{\mathrm{lip}}=0.
\end{cases}
\]

The supporting-normal lower saddle is

\[
\beta
=
\sup\left(
\{0\}\cup
\left\{
\langle n,F_0\rangle
-\sigma_{T_{\mathcal K}}(n)
-\Phi_R(\|J^\top n\|_2):
n\in\mathcal Z_{\mathcal K}^{1}
\right\}
\right).
\tag{3}
\]

This is the usual conic \(v_{*,\mathrm{low}}^{\mathcal K}\) after whitening. Stating (3) explicitly also removes any possible ambiguity about the normalization of the dual cone.

### Claim

\[
\boxed{
\sup_{F\in\mathcal H_{W,\widehat D}}
\inf_{u\in B_R}
\operatorname{dist}_2(F(u),T_{\mathcal K})
=
\beta.
}
\tag{4}
\]

Moreover,

\[
\boxed{
\sup_{F\in\mathcal H_{W,\widehat D}}
\inf_{\mu\in\mathcal P(B_R)}
\operatorname{dist}_2\!\left(
\mathbb E_\mu[F(u)],T_{\mathcal K}
\right)
=
\beta.
}
\tag{5}
\]

Neither full row rank of \(J\), smoothness of the cone boundary, nor uniqueness of an optimizing cone face is required.

---

## 1.1 Why the \(C^{1,1}\) class satisfies the hypotheses

For an admissible \(F\), the integral Taylor formula gives

\[
F(u)-F_0-Ju
=
\int_0^1(DF(tu)-DF(0))u\,dt.
\]

Therefore,

\[
\begin{aligned}
\|F(u)-F_0-Ju\|_2
&\le
\int_0^1 L_{\mathrm{lip}}t\|u\|_2^2\,dt\\
&=
\frac{L_{\mathrm{lip}}}{2}\|u\|_2^2.
\end{aligned}
\]

For the aligned quadratic (2),

\[
DF_n(u)=J+L_{\mathrm{lip}}nu^\top.
\]

Hence

\[
\begin{aligned}
\|DF_n(u)-DF_n(v)\|_{\mathrm{op}}
&=
L_{\mathrm{lip}}\|n(u-v)^\top\|_{\mathrm{op}}\\
&=
L_{\mathrm{lip}}\|u-v\|_2.
\end{aligned}
\]

It also has exactly the prescribed jet at zero. Thus (1) and (2) hold.

---

## 1.2 Lower bound — An aligned quadratic already attains the dual guarantee

Fix \(n\in\mathcal Z_{\mathcal K}^{1}\).

For every \(y\in Y\),

\[
\operatorname{dist}_2(y,T_{\mathcal K})
\ge
\langle n,y\rangle-\sigma_{T_{\mathcal K}}(n).
\tag{6}
\]

Indeed, for any \(t\in T_{\mathcal K}\),

\[
\|y-t\|_2
\ge \langle n,y-t\rangle
\ge \langle n,y\rangle-\sigma_{T_{\mathcal K}}(n).
\]

Apply (6) to \(F_n(u)\):

\[
\begin{aligned}
\operatorname{dist}_2(F_n(u),T_{\mathcal K})
\ge{}&
\langle n,F_0\rangle-\sigma_{T_{\mathcal K}}(n)\\
&+\langle J^\top n,u\rangle
+\frac{L_{\mathrm{lip}}}{2}\|u\|_2^2.
\end{aligned}
\]

Minimizing the final two terms over \(B_R\) gives

\[
\inf_{u\in B_R}
\left(
\langle J^\top n,u\rangle+
\frac{L_{\mathrm{lip}}}{2}\|u\|_2^2
\right)
=
-\Phi_R(\|J^\top n\|_2).
\]

Consequently,

\[
v_{*,\mathrm{det}}^{\mathcal K}\ge\beta.
\tag{7}
\]

Exactly the same argument holds for mixtures, because

\[
\begin{aligned}
\operatorname{dist}_2(\mathbb E_\mu F_n,T_{\mathcal K})
&\ge
\mathbb E_\mu\langle n,F_n(u)\rangle
-\sigma_{T_{\mathcal K}}(n)\\
&\ge
\langle n,F_0\rangle-\sigma_{T_{\mathcal K}}(n)
-\Phi_R(\|J^\top n\|_2).
\end{aligned}
\]

Therefore,

\[
v_{*,\mathrm{rand}}^{\mathcal K}\ge\beta.
\tag{8}
\]

The difficult direction is the deterministic upper bound.

---

## 1.3 The missing lemma — A self-consistent supporting normal

**Lemma 1C.1 — Continuous best-response fixed point.**

Suppose \(F\) is continuous and satisfies (1). If

\[
F(B_R)\cap T_{\mathcal K}=\varnothing,
\]

then, for every \(\varepsilon>0\), there is \(u_\varepsilon\in B_R\) and a unit supporting normal \(n_\varepsilon\) at the projection of \(F(u_\varepsilon)\) such that

\[
u_\varepsilon\in
\underset{v\in B_R}{\arg\min}
\left[
\langle J^\top n_\varepsilon,v\rangle
+
\frac{L_{\mathrm{lip}}+\varepsilon}{2}\|v\|_2^2
\right].
\tag{9}
\]

### Proof

Let \(P_T\) denote Euclidean projection onto \(T_{\mathcal K}\).

Projection onto a nonempty closed convex set is single-valued and continuous. In particular, if \(p=P_T(y)\), then

\[
\langle y-p,t-p\rangle\le0
\qquad\forall t\in T_{\mathcal K}.
\tag{10}
\]

This follows by differentiating at zero the squared distance from \(y\) to \(p+s(t-p)\) for \(0\le s\le1\).

Applying (10) to two projections also yields

\[
\|P_T(y)-P_T(z)\|_2^2
\le
\langle P_T(y)-P_T(z),y-z\rangle,
\]

and hence the required continuity.

Because \(F(B_R)\) avoids \(T_{\mathcal K}\), define

\[
n(u)=
\frac{F(u)-P_T(F(u))}
{\|F(u)-P_T(F(u))\|_2}.
\tag{11}
\]

This is a continuous map from \(B_R\) into the unit sphere.

Moreover, (10) proves that

\[
\sigma_{T_{\mathcal K}}(n(u))
=
\langle n(u),P_T(F(u))\rangle.
\tag{12}
\]

For fixed \(\varepsilon>0\), define

\[
\boxed{
\Psi_\varepsilon(u)
=
P_{B_R}\left(
-\frac{J^\top n(u)}{L_{\mathrm{lip}}+\varepsilon}
\right).
}
\tag{13}
\]

Every operation in (13) is continuous. Thus

\[
\Psi_\varepsilon:B_R\longrightarrow B_R
\]

is a continuous self-map of a compact convex ball.

By Brouwer's fixed-point theorem, there exists

\[
u_\varepsilon=\Psi_\varepsilon(u_\varepsilon).
\]

Set \(n_\varepsilon=n(u_\varepsilon)\). Completing the square shows that (13) is exactly the unique minimizer in (9). ∎

### Foundational detail: the topological step

No differentiability of the nearest-face selection is being assumed here.

For completeness, the required finite-dimensional Brouwer statement follows from the standard Sperner argument. Enclose \(B_R\) in a simplex and extend its self-map by composing with \(P_{B_R}\). In barycentric coordinates, label each triangulation vertex \(x\) by an index \(i\) with \(x_i>\Psi_i(x)\), unless \(x\) is already fixed. Such an index exists because the coordinate sums agree, and it cannot label a vertex with \(x_i=0\).

Sperner's parity argument gives a fully labeled simplex: count incidences of facets carrying labels \(0,\ldots,p-1\). Interior facets contribute twice, boundary facets contribute an odd number by dimension induction, and a top-dimensional simplex contributes an odd number precisely when fully labeled. Repeated barycentric subdivision has mesh tending to zero. Taking a convergent subsequence of fully labeled simplices gives a common limit \(x\) with \(x_i\ge\Psi_i(x)\) for every \(i\). Equality of coordinate sums forces equality in every coordinate.

The limit lies in \(B_R\), because the extended map takes values there.

Thus the only topological ingredient is valid in every finite \(p_{\mathrm{dim}}\), including rank-deficient Jacobian regimes.

---

## 1.4 Deterministic upper bound

Fix any admissible \(F\).

If \(F(B_R)\cap T_{\mathcal K}\ne\varnothing\), then

\[
v^*_{\mathrm{det}}(F)=0\le\beta.
\]

Otherwise apply Lemma 1C.1. Write

\[
u=u_\varepsilon,\qquad n=n_\varepsilon.
\]

Because \(n\) is the normalized projection residual, (12) gives the exact equality

\[
\operatorname{dist}_2(F(u),T_{\mathcal K})
=
\langle n,F(u)\rangle-\sigma_{T_{\mathcal K}}(n).
\tag{14}
\]

The Taylor envelope now implies

\[
\begin{aligned}
\operatorname{dist}_2(F(u),T_{\mathcal K})
\le{}&
\langle n,F_0\rangle-\sigma_{T_{\mathcal K}}(n)\\
&+\langle J^\top n,u\rangle
+\frac{L_{\mathrm{lip}}}{2}\|u\|_2^2.
\end{aligned}
\tag{15}
\]

From the best-response property (9), for every \(v\in B_R\),

\[
\begin{aligned}
&\langle J^\top n,u\rangle
+\frac{L_{\mathrm{lip}}}{2}\|u\|_2^2\\
&\quad\le
\langle J^\top n,v\rangle
+\frac{L_{\mathrm{lip}}}{2}\|v\|_2^2
+\frac{\varepsilon R^2}{2}.
\end{aligned}
\tag{16}
\]

Minimize the right-hand side over \(v\).

Combining (15) and (16),

\[
\begin{aligned}
v^*_{\mathrm{det}}(F)
&\le
\operatorname{dist}_2(F(u_\varepsilon),T_{\mathcal K})\\
&\le
\langle n_\varepsilon,F_0\rangle
-\sigma_{T_{\mathcal K}}(n_\varepsilon)
-\Phi_R(\|J^\top n_\varepsilon\|_2)
+\frac{\varepsilon R^2}{2}\\
&\le
\beta+\frac{\varepsilon R^2}{2}.
\end{aligned}
\]

This holds for every \(\varepsilon>0\). Therefore,

\[
v^*_{\mathrm{det}}(F)\le\beta.
\]

Taking the supremum over \(F\),

\[
v_{*,\mathrm{det}}^{\mathcal K}\le\beta.
\tag{17}
\]

Finally, Dirac measures are admissible randomized edits, so

\[
v_{*,\mathrm{rand}}^{\mathcal K}
\le v_{*,\mathrm{det}}^{\mathcal K}.
\]

Together with (7), (8), and (17),

\[
\boxed{
\beta
\le
v_{*,\mathrm{rand}}^{\mathcal K}
\le
v_{*,\mathrm{det}}^{\mathcal K}
\le
\beta.
}
\]

This proves Theorem 1C. ∎

---

## 1.5 Consequences for the `t=9` kink witness

Using the supplied numerical anchors:

| Quantity | Value | New interpretation |
|---|---:|---|
| \(v_{*,\mathrm{low}}^{\mathcal K}\) | `0.41315598325876535` | Exact minimax value, up to the numerical evaluation of the lower saddle |
| \(v_{*,\mathrm{rand}}^{\mathcal K}\) | `0.41315598325876535` | Exact same value |
| \(v_{*,\mathrm{det}}^{\mathcal K}\) | **`0.41315598325876535`** | **Now mathematically identified** |
| \(v_{*,\mathrm{up}}^{\mathcal K}\) | `0.4155713961851173` | Valid but potentially non-tight upper envelope |
| \(\Delta_{\mathrm{kink}}\) | `0.0024154129263519453` | Relaxation gap, not a deterministic minimax gap |

Thus, conditional on the supplied evaluation of \(v_{*,\mathrm{low}}^{\mathcal K}\),

\[
\boxed{
\sup_{F\in\mathcal H_{W,\widehat D}}
\inf_{\|u\|\le R}
\operatorname{dist}_2(F(u),T_{\mathcal K})
=
0.41315598325876535.
}
\]

The seven unsuccessful \(C^{1,1}\) search families were not merely unlucky. They were searching for an impossible witness.

### Why the kink argument appeared to leave a gap

At a kink, choosing one radius against several competing supporting normals can indeed be suboptimal.

But the deterministic edit is a **vector**, not merely a radius. For each continuous \(F\), the map

\[
u\longmapsto
\text{best edit against the actual supporting normal at }F(u)
\]

has a fixed point. At that point, the primal edit and actual output normal are mutually consistent.

This is precisely the information lost by the scalar radius-only upper envelope.

### What this does not say

It does **not** assert

\[
\inf_\mu\operatorname{dist}_2(\mathbb E_\mu F,T_{\mathcal K})
=
\inf_u\operatorname{dist}_2(F(u),T_{\mathcal K})
\]

for every individual \(F\).

Your existing `F_kink` example with deterministic loss \(0.3\) and randomized loss approximately zero remains entirely consistent with Theorem 1C.

The equality concerns the **worst-case value over the admissible map class**.

---

## 1.6 Important quantifier audit

The theorem above uses

\[
\sup_F\inf_\mu
\operatorname{dist}_2(\mathbb E_\mu F,T_{\mathcal K}),
\]

not

\[
\inf_\mu\sup_F
\operatorname{dist}_2(\mathbb E_\mu F,T_{\mathcal K}).
\]

These cannot generally be interchanged.

There is even a simple exact example:

\[
p_{\mathrm{dim}}=1,\quad m=2,\quad
T_{\mathcal K}=\mathbb R_-^2,\quad
R=3,\quad L_{\mathrm{lip}}=1,
\]

\[
F_0=(3/2,11/2),\qquad
J=(1,3)^\top.
\]

For an edit mixture of mean \(a\), the two axis-aligned adversarial quadratics imply a worst-case loss at least

\[
\max\left\{
\frac32+a+\frac12a^2,\;
\frac{11}{2}+3a+\frac12a^2
\right\}.
\]

Its minimum is \(3/2\), attained at \(a=-2\). The Dirac edit at \(-2\) attains that upper bound, because the affine output is \((-1/2,-1/2)\) and the Taylor remainder radius is \(2\).

On the other hand, for every unit \(n=(n_1,n_2)\ge0\), evaluating its lower saddle at \(u=-2\) gives at most

\[
2-\frac12(n_1+n_2)\le\frac32.
\]

Equality in the final inequality requires an axis direction, but both axes have strictly smaller minimized values, namely \(1\). Compactness gives \(\beta<3/2\).

Hence

\[
\sup_F\inf_\mu(\cdots)
<
\inf_\mu\sup_F(\cdots)
\]

in this example.

**Recommendation for G1-B:** explicitly record the order of these quantifiers in the acceptance matrix. The deterministic collapse theorem is independent of this potential notation ambiguity because its proof directly identifies the supporting-normal saddle (3).

---

# 2. FRONTIER B(i) — Depth-3 coupled ReLU-LoRA localization

Before extending Track 6C, one premise requires correction.

## 2.1 Strict CRI is not generally necessary

**Classification: `EXPLICIT_COUNTEREXAMPLE`.**

Consider two groups,

\[
x_1=(a,b)\in\mathbb R^2,\qquad x_2=t\in\mathbb R,
\]

and the program

\[
\begin{aligned}
\min\quad &\sqrt{a^2+b^2}+|t|\\
\text{s.t.}\quad & a+t\ge1,\\
& b-t=0,\\
& a^2+b^2+t^2\le4.
\end{aligned}
\tag{18}
\]

The equality \(b-t=0\) is the non-leakage constraint.

For every feasible point,

\[
\sqrt{a^2+b^2}+|t|
\ge a+|t|
\ge a+t
\ge1.
\]

Equality throughout forces \(b=0\), and hence \(t=0\), followed by \(a=1\).

Consequently,

\[
x^\star=((1,0),0)
\]

is the unique optimizer.

However, the multiplier \(\lambda\) for \(a+t\ge1\) and multiplier \(\nu\) for \(b-t=0\) must satisfy, on the active group,

\[
(\lambda,-\nu)=(1,0).
\]

Thus \(\lambda=1\), \(\nu=0\), and the off-support dual score is

\[
|\lambda+\nu|=1.
\]

Therefore,

\[
\boxed{\rho_{\mathrm{CRI}}=1
\quad\text{but the optimizer is unique}.}
\]

This is true even when minimizing the off-support score over all restricted KKT multipliers, because the multipliers here are forced.

The correct general distinction is:

- \(\rho_{\mathrm{CRI}}<1\): strict off-support exclusion certificate.
- \(\rho_{\mathrm{CRI}}=1\): exposed-face analysis is necessary.
- \(\rho_{\mathrm{CRI}}>1\): the specified restricted certificate fails. If this is the best possible restricted ratio and KKT necessity holds, the candidate cannot be a global convex optimizer.

The acceptance matrix itself describes CRI as sufficient, which is the defensible version.

---

## 2.2 Explicit Depth-3 model

Because the complete definitions of the original Track 6C dictionary and CRI are not included in the matrix, I will give a precise extension using the standard weighted, cone-restricted KKT formulation.

Let the parameter space have both a layer decomposition and a neuron-group decomposition:

\[
X=X^{(1)}\oplus X^{(2)}
=\bigoplus_{j=1}^{G_{\mathrm{grp}}}X_j.
\]

Write

\[
x=(x^{(1)},x^{(2)}),
\qquad
P_w(x)=\sum_{j=1}^{G_{\mathrm{grp}}}w_j\|x_j\|_2,
\qquad w_j>0.
\]

Retain the canonical Track 6 notation

\[
C=J_{\mathrm{NL}},
\qquad
\mathcal N_{\mathrm{NL}}=\ker C,
\qquad
V_S=E_S\cap\mathcal N_{\mathrm{NL}}.
\]

Consider a depth-3 network with two edited layers and fixed readout:

\[
Y_s(x)=
W_3\,\sigma\!\left(
W_2(x^{(2)})\,
\sigma(W_1(x^{(1)})\xi_s)
\right),
\tag{19}
\]

where \(\sigma\) is coordinatewise ReLU.

The causal response rows are

\[
f_i(x)=
\sum_s c_{is}^\top\big(Y_s(x)-Y_s(0)\big),
\qquad i=1,\ldots,m.
\]

The actual causal constraints are

\[
f_i(x)\ge b_i,\qquad
x\in\mathcal N_{\mathrm{NL}},\qquad
\|x\|_2\le R.
\tag{20}
\]

Exact output equalities can be represented by paired signed rows.

The minimal causal support family is defined independently of the convex relaxation:

\[
k^\star=\min\{|\operatorname{supp}_G(x)|:x\text{ satisfies (20)}\},
\]

\[
\mathscr S^\star
=
\{\operatorname{supp}_G(x):x\text{ satisfies (20)},\
|\operatorname{supp}_G(x)|=k^\star\}.
\]

If \(\mathscr S^\star=\{S^\star\}\), the minimal causal support is identifiable.

This distinction matters: minimizing \(P_w\) is not the definition of minimal cardinality support.

---

## 2.3 Coupled LoRA parameterization

For \(\ell=1,2\), write

\[
W_\ell(x^{(\ell)})
=
W_{\ell,0}
+\mathcal L_{\ell,0}x^{(\ell)}
+Q_\ell(x^{(\ell)}),
\tag{21}
\]

where, for joint LoRA factor editing,

\[
x^{(\ell)}=(\Delta B_\ell,\Delta A_\ell),
\]

\[
\mathcal L_{\ell,0}x^{(\ell)}
=
\Delta B_\ell A_{\ell,0}
+B_{\ell,0}\Delta A_\ell,
\]

\[
Q_\ell(x^{(\ell)})
=
\Delta B_\ell\Delta A_\ell.
\]

Here \(W_{\ell,0}\) includes the original LoRA contribution.

Use the Frobenius product norm on each factor pair. Introduce

\[
\eta_\ell=
\begin{cases}
1,&\text{joint LoRA editing},\\
0,&\text{affine editing or one frozen factor}.
\end{cases}
\]

The layer Hessian obeys

\[
\|D^2W_\ell[h_\ell,k_\ell]\|_{\mathrm{op}}
\le
\eta_\ell\|h_\ell\|_2\|k_\ell\|_2.
\tag{22}
\]

Indeed, for joint factor changes,

\[
D^2W_\ell[h_\ell,k_\ell]
=
h_{B,\ell}k_{A,\ell}+k_{B,\ell}h_{A,\ell},
\]

and the matrix product inequality followed by Cauchy–Schwarz proves (22).

Define

\[
a_\ell=\|\mathcal L_{\ell,0}\|_{2\to F},
\]

\[
d_\ell=a_\ell R+\frac{\eta_\ell}{2}R^2,
\qquad
c_\ell=\|W_{\ell,0}\|_{\mathrm{op}}+d_\ell,
\qquad
t_\ell=a_\ell+\eta_\ell R.
\tag{23}
\]

Then throughout \(B_R\),

\[
\begin{aligned}
\|W_\ell(x^{(\ell)})-W_{\ell,0}\|_{\mathrm{op}}&\le d_\ell,\\
\|W_\ell(x^{(\ell)})\|_{\mathrm{op}}&\le c_\ell,\\
\|DW_\ell(x^{(\ell)})h_\ell\|_{\mathrm{op}}&\le t_\ell\|h_\ell\|_2.
\end{aligned}
\tag{24}
\]

The distinction between \(R/2\) in the origin-centered value bound and \(R\) in the derivative bound is essential and agrees with your Track 4B correction.

---

## 2.4 Certified ReLU activation stability

A sufficient fixed-gate condition is, for every sample \(s\),

\[
\min_a |(W_{1,0}\xi_s)_a|
>
d_1\|\xi_s\|_2,
\tag{25}
\]

and

\[
\min_a
\left|
\left(W_{2,0}\sigma(W_{1,0}\xi_s)\right)_a
\right|
>
\left(
d_2\|W_{1,0}\|_{\mathrm{op}}+c_2d_1
\right)\|\xi_s\|_2.
\tag{26}
\]

To prove (26), put

\[
h_s(x)=\sigma(W_1(x^{(1)})\xi_s).
\]

The ReLU nonexpansiveness inequality yields

\[
\|h_s(x)-h_s(0)\|_2\le d_1\|\xi_s\|_2.
\]

Consequently,

\[
\begin{aligned}
&\|W_2(x^{(2)})h_s(x)-W_{2,0}h_s(0)\|_2\\
&\qquad\le
d_2\|h_s(0)\|_2+c_2\|h_s(x)-h_s(0)\|_2\\
&\qquad\le
(d_2\|W_{1,0}\|_{\mathrm{op}}+c_2d_1)\|\xi_s\|_2.
\end{aligned}
\]

A coordinate cannot change sign under a perturbation smaller than its absolute baseline value.

Thus (25)–(26) certify fixed diagonal masks \(D_{1s},D_{2s}\) on the entire trust ball.

These conditions are sufficient, not necessary.

---

# 3. Theorem 6D — Coupled Hessian and global support recovery

## 3.1 Exact coupled Hessian

**Classification: `PROVED_EXACT`.**

Inside the certified activation region, define the scalar bilinear form

\[
\mathcal B_i(P,Q)
=
\sum_s
c_{is}^\top W_3D_{2s}P D_{1s}Q\xi_s.
\]

Then

\[
f_i(x)=
\mathcal B_i(W_2(x^{(2)}),W_1(x^{(1)}))
-\mathcal B_i(W_{2,0},W_{1,0}).
\tag{27}
\]

Let

\[
\gamma_i=
\sum_s
\|D_{2s}W_3^\top c_{is}\|_2\|\xi_s\|_2.
\]

It follows directly that

\[
|\mathcal B_i(P,Q)|
\le
\gamma_i\|P\|_{\mathrm{op}}\|Q\|_{\mathrm{op}}.
\]

For directions \(h=(h_1,h_2)\) and \(k=(k_1,k_2)\), the exact Hessian is

\[
\boxed{
\begin{aligned}
D^2f_i(x)[h,k]
={}&\mathcal B_i(D^2W_2[h
