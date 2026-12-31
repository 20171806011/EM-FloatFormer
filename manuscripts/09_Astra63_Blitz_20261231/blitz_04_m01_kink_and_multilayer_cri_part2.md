# Continuation: 04_m01_kink_and_multilayer_cri

> **Model**: `gpt-6.3-astra` | **Effort**: `medium` | **Prev**: `resp_03f35cce756acbf4006b365a282e3487d2bff22debd274a833` | **Resp**: `resp_03f35cce756acbf4006b36604c2ff087d28757aff31277eb05` | **Status**: `completed` | **Elapsed**: `583.99s` | **Usage**: `{"input_tokens": 55146, "input_tokens_details": {"cache_write_tokens": 55143, "cache_write_tokens_details": {"ttl_12h_tokens": 0, "ttl_30m_tokens": 55143}, "cached_tokens": 0}, "output_tokens": 32994, "output_tokens_details": {"reasoning_tokens": 63}, "total_tokens": 88140}`

---

_2,k_2],W_1)\\
&+\mathcal B_i(W_2,D^2W_1[h_1,k_1])\\
&+\mathcal B_i(DW_2[h_2],DW_1[k_1])\\
&+\mathcal B_i(DW_2[k_2],DW_1[h_1]).
\end{aligned}
}
\tag{28}
\]

All layer maps and their derivatives on the right-hand side are evaluated at the corresponding components of \(x\).

The first two terms are the **within-layer LoRA Hessians**. The final two terms are the **cross-layer bilinear Hessian coupling**.

In particular, freezing one LoRA factor at each layer eliminates the first two terms, but it does **not** eliminate the last two terms.

This is the principal mathematical difference between Track 4B and the proposed depth-3 extension.

### Proof

Differentiate (27) once using the product rule for a continuous bilinear mapping:

\[
Df_i(x)[h]
=
\mathcal B_i(DW_2[h_2],W_1)
+
\mathcal B_i(W_2,DW_1[h_1]).
\]

Differentiating this identity in direction \(k\) gives the four terms in (28), with no Taylor approximation involved. ∎

### Important polynomial-degree distinction

Even with completely fixed ReLU masks:

- Two affine layer edits produce a polynomial of degree at most two.
- One joint LoRA edit and one affine layer edit produce degree at most three.
- Two joint LoRA edits produce degree at most four.

Thus it would be incorrect to describe the general two-layer joint-LoRA model as an exactly quadratic network.

Equation (28), in contrast, is an exact Hessian identity in every one of these cases.

---

## 3.2 Sharp two-layer curvature envelope from the layerwise bounds

Set \(k=h\) in (28). Using (22)–(24),

\[
\begin{aligned}
|D^2f_i(x)[h,h]|
\le\gamma_i\big(
&c_2\eta_1\|h_1\|_2^2\\
&+2t_1t_2\|h_1\|_2\|h_2\|_2\\
&+c_1\eta_2\|h_2\|_2^2
\big).
\end{aligned}
\tag{29}
\]

Define the two-layer curvature matrix

\[
\boxed{
K_{\mathrm{depth3}}=
\begin{pmatrix}
c_2\eta_1&t_1t_2\\
t_1t_2&c_1\eta_2
\end{pmatrix}.
}
\tag{30}
\]

Its largest eigenvalue is

\[
\lambda_{\max}(K_{\mathrm{depth3}})
=
\frac{
c_2\eta_1+c_1\eta_2+
\sqrt{(c_2\eta_1-c_1\eta_2)^2+4t_1^2t_2^2}
}{2}.
\]

Consequently, a valid global rowwise curvature modulus is

\[
\boxed{
L_i^{(3)}
=
\frac{\gamma_i}{2}
\left[
c_2\eta_1+c_1\eta_2+
\sqrt{(c_2\eta_1-c_1\eta_2)^2+4t_1^2t_2^2}
\right].
}
\tag{31}
\]

### Proof

Let

\[
v=(\|h_1\|_2,\|h_2\|_2)^\top.
\]

Equation (29) becomes

\[
|D^2f_i(x)[h,h]|
\le \gamma_i v^\top K_{\mathrm{depth3}}v.
\]

The Rayleigh quotient gives

\[
v^\top K_{\mathrm{depth3}}v
\le
\lambda_{\max}(K_{\mathrm{depth3}})\|v\|_2^2.
\]

Since

\[
\|v\|_2^2=\|h_1\|_2^2+\|h_2\|_2^2=\|h\|_2^2,
\]

we obtain

\[
|D^2f_i(x)[h,h]|
\le L_i^{(3)}\|h\|_2^2.
\]

This proves (31). ∎

The eigenvalue expression is the optimal scalar collapse of the quadratic majorant (29). It need not be the exact smallest curvature modulus of a particular network, because cancellations may occur inside \(\mathcal B_i\).

### Sanity check: pure cross-layer bilinearity

If both layer edits are affine,

\[
\eta_1=\eta_2=0,
\]

and hence

\[
K_{\mathrm{depth3}}
=
\begin{pmatrix}
0&t_1t_2\\
t_1t_2&0
\end{pmatrix}.
\]

The resulting modulus is

\[
\boxed{L_i^{(3)}=\gamma_i t_1t_2.}
\]

It is generally nonzero.

For the scalar network

\[
f(u,v)=(1+u)(1+v)-1,
\]

the Hessian is exactly

\[
D^2f=
\begin{pmatrix}0&1\\1&0\end{pmatrix},
\]

whose spectral norm is \(1\). The bound above attains equality.

Any purported two-layer localization theorem that sets curvature to zero merely because both individual layer parameterizations are affine is therefore unsound.

---

## 3.3 An anisotropic PSD envelope retaining the layer structure

The matrix \(K_{\mathrm{depth3}}\) in (30) need not be positive semidefinite. It must not automatically be inserted as a convex quadratic constraint.

Instead, for every \(\omega>0\), Young's inequality gives

\[
2t_1t_2ab
\le
t_1t_2\left(\omega a^2+\omega^{-1}b^2\right).
\]

Define

\[
\boxed{
H_i(\omega)
=
\gamma_i
\begin{pmatrix}
(c_2\eta_1+\omega t_1t_2)I_{X^{(1)}}&0\\
0&(c_1\eta_2+\omega^{-1}t_1t_2)I_{X^{(2)}}
\end{pmatrix}.
}
\tag{32}
\]

Then

\[
H_i(\omega)\succeq0
\]

and

\[
-H_i(\omega)\preceq D^2f_i(x)\preceq H_i(\omega)
\qquad \forall x\in B_R.
\]

More generally, let \(H_i^-,H_i^+\succeq0\) satisfy

\[
\boxed{
-H_i^-\preceq D^2f_i(x)\preceq H_i^+
\quad\forall x\in B_R.
}
\tag{33}
\]

Possible choices include

\[
H_i^-=H_i^+=L_i^{(3)}I,
\]

or the anisotropic envelope (32).

When the network is exactly quadratic with constant Hessian \(D_i\), tighter one-sided choices are available:

\[
H_i^+=(D_i)_+,\qquad
H_i^-=(-D_i)_+,
\]

where \((D_i)_+\) denotes the positive spectral part.

### Global Taylor consequence

For \(x,y\in B_R\) and \(h=y-x\),

\[
\boxed{
-\frac12\langle h,H_i^-h\rangle
\le
f_i(y)-f_i(x)-Df_i(x)[h]
\le
\frac12\langle h,H_i^+h\rangle.
}
\tag{34}
\]

Indeed,

\[
f_i(y)-f_i(x)-Df_i(x)[h]
=
\int_0^1(1-t)D^2f_i(x+th)[h,h]\,dt.
\]

The entire segment lies in \(B_R\), and integrating (33) proves (34).

---

# 3.4 Theorem 6D.1 — Sound coupled Depth-3 SOCP localization

**Classification: `PROVED_EXACT` for the certificate; `CERTIFIED_INNER` for the nonlinear feasible set.**

Let

\[
M=Df(0),
\]

and, because \(f(0)=0\), define the lower and upper response envelopes

\[
\underline f_i(x)
=
M_i x-\frac12\langle x,H_i^-x\rangle,
\]

\[
\overline f_i(x)
=
M_i x+\frac12\langle x,H_i^+x\rangle.
\]

From (34),

\[
\underline f_i(x)\le f_i(x)\le\overline f_i(x)
\qquad\forall x\in B_R.
\tag{35}
\]

Consider the following convex program:

\[
\boxed{
\begin{aligned}
\mathsf P_{\mathrm{depth3}}:\quad
\min_x\quad &P_w(x)=\sum_jw_j\|x_j\|_2\\
\mathrm{s.t.}\quad&
M_i x-\frac12\langle x,H_i^-x\rangle\ge b_i,
\quad i=1,\ldots,m,\\
&Cx=0,\\
&\|x\|_2\le R.
\end{aligned}
}
\tag{36}
\]

Because \(H_i^-\succeq0\), every nonlinear constraint admits an exact rotated second-order-cone representation. For example, with \(H_i^-=D_i^\top D_i\),

\[
2(M_i x-b_i)\cdot 1\ge\|D_i x\|_2^2,
\qquad M_ix-b_i\ge0.
\]

Every feasible point of (36) is genuinely feasible for the actual network constraints (20).

The converse is not asserted.

---

## The restricted KKT certificate

Suppose \(x^\star\) is feasible for (36), with support

\[
S^\star=\operatorname{supp}_G(x^\star).
\]

Let

\[
\lambda\in\mathbb R_+^m,\qquad
\nu\in\mathbb R^{m_{\mathrm{NL}}},\qquad
\tau\ge0
\]

be multipliers satisfying complementary slackness:

\[
\lambda_i\left(
\underline f_i(x^\star)-b_i
\right)=0,
\tag{37}
\]

\[
\tau(R^2-\|x^\star\|_2^2)=0.
\tag{38}
\]

Define

\[
Q=\tau I+\sum_{i=1}^m\lambda_iH_i^-,
\tag{39}
\]

and the coupled adjoint score

\[
\boxed{
z=M^\top\lambda-C^\top\nu-Qx^\star.
}
\tag{40}
\]

Require active-group stationarity:

\[
z_j=w_j\frac{x_j^\star}{\|x_j^\star\|_2},
\qquad j\in S^\star.
\tag{41}
\]

The Depth-3 CRI ratio is

\[
\boxed{
\rho_{\mathrm{CRI}}^{(3)}
=
\max_{j\notin S^\star}
\frac{\|z_j\|_2}{w_j}.
}
\tag{42}
\]

The maximum over an empty complement is taken as zero.

The term

\[
-\sum_i\lambda_iH_i^-x^\star
\]

is the necessary curvature correction to the single-layer linear adjoint.

---

## The theorem

If

\[
\rho_{\mathrm{CRI}}^{(3)}\le1,
\]

then \(x^\star\) is a global optimizer of (36).

Moreover, for every feasible \(y\), setting \(h=y-x^\star\),

\[
\boxed{
\begin{aligned}
P_w(y)-P_w(x^\star)
\ge{}&
(1-\rho_{\mathrm{CRI}}^{(3)})
\sum_{j\notin S^\star}w_j\|y_j\|_2\\
&+\frac12\langle h,Qh\rangle.
\end{aligned}
}
\tag{43}
\]

Therefore:

1. If \(\rho_{\mathrm{CRI}}^{(3)}<1\), every optimizer has support contained in \(S^\star\).

2. If also

   \[
   \ker Q\cap V_{S^\star}=\{0\},
   \tag{44}
   \]

   then \(x^\star\) is the unique optimizer.

3. More generally, even when (44) fails, uniqueness follows if

   \[
   \boxed{
   \ker Q\cap V_{S^\star}
   \cap
   \bigcap_{i:\lambda_i>0}\ker M_i
   =
   \{0\}.
   }
   \tag{45}
   \]

4. If \(S^\star\) is independently established as a minimum-cardinality causal support for the actual network, then strict CRI implies every optimizer of (36) has exactly support \(S^\star\), even if uniqueness of the parameter vector has not been established.

---

## Proof by an exact primal-dual gap identity

Because of (41) and \(x_j^\star=0\) off support,

\[
P_w(x^\star)=\langle z,x^\star\rangle.
\]

Thus

\[
P_w(y)-P_w(x^\star)
=
\sum_j\left(
w_j\|y_j\|_2-\langle z_j,y_j\rangle
\right)+\langle z,h\rangle.
\tag{46}
\]

Both \(x^\star\) and \(y\) lie in \(\ker C\), so

\[
\langle C^\top\nu,h\rangle=0.
\]

For each response row,

\[
\begin{aligned}
\underline f_i(y)-\underline f_i(x^\star)
={}&
M_i h-\langle H_i^-x^\star,h\rangle\\
&-\frac12\langle h,H_i^-h\rangle.
\end{aligned}
\tag{47}
\]

Also,

\[
-\tau\langle x^\star,h\rangle
=
\frac{\tau}{2}
\left(
\|x^\star\|_2^2-\|y\|_2^2+\|h\|_2^2
\right).
\tag{48}
\]

Substitute (40), (47), and (48) into (46). Complementary slackness yields the exact identity

\[
\boxed{
\begin{aligned}
P_w(y)-P_w(x^\star)
={}&
\sum_j
\left(w_j\|y_j\|_2-\langle z_j,y_j\rangle\right)\\
&+\sum_i\lambda_i\left(\underline f_i(y)-b_i\right)\\
&+\frac{\tau}{2}(R^2-\|y\|_2^2)\\
&+\frac12\langle h,Qh\rangle.
\end{aligned}
}
\tag{49}
\]

Every term on the right is nonnegative:

- The first sum is nonnegative by \(\|z_j\|_2\le w_j\).
- The second sum is nonnegative by feasibility and \(\lambda_i\ge0\).
- The third term is nonnegative by the trust-region constraint.
- The final term is nonnegative because \(Q\succeq0\).

This proves global optimality.

Furthermore, for \(j\notin S^\star\),

\[
\begin{aligned}
w_j\|y_j\|_2-\langle z_j,y_j\rangle
&\ge(w_j-\|z_j\|_2)\|y_j\|_2\\
&\ge
(1-\rho_{\mathrm{CRI}}^{(3)})w_j\|y_j\|_2.
\end{aligned}
\]

Dropping the remaining nonnegative terms proves (43).

If strict CRI holds and \(y\) is another optimizer, (43) forces

\[
y_j=0,\qquad j\notin S^\star,
\]

and

\[
\langle h,Qh\rangle=0.
\]

Since \(Q\succeq0\),

\[
Qh=0.
\]

Thus \(h\in V_{S^\star}\cap\ker Q\), proving uniqueness under (44).

For the stronger criterion (45), observe from

\[
Q=\tau I+\sum_i\lambda_iH_i^-
\]

that \(Qh=0\) implies

\[
H_i^-h=0\qquad\text{whenever }\lambda_i>0.
\]

Equality in (49) additionally implies

\[
\underline f_i(y)=\underline f_i(x^\star)=b_i
\quad\text{for every }i\text{ with }\lambda_i>0.
\]

Equation (47) now reduces to

\[
M_i h=0.
\]

Condition (45) therefore forces \(h=0\).

Finally, if every optimizer is supported in \(S^\star\), and a proper subset of \(S^\star\) would contradict minimum-cardinality causal feasibility, then every optimizer has exactly support \(S^\star\). ∎

---

# 3.5 Theorem 6D.2 — Exact critical-face characterization at \(\rho_{\mathrm{CRI}}^{(3)}=1\)

**Classification: `PROVED_EXACT`.**

This result replaces an incorrect strict-CRI iff statement.

Assume a certificate satisfying (37)–(42) with

\[
\rho_{\mathrm{CRI}}^{(3)}\le1.
\]

Define the saturated dual group set

\[
I_{\mathrm{sat}}
=
\{j:\|z_j\|_2=w_j\}.
\]

For every saturated group let

\[
e_j=\frac{z_j}{w_j}.
\]

Define the exposed primal cone

\[
\mathscr R(z)
=
\left\{
y:
\begin{array}{ll}
y_j=\alpha_je_j,\quad\alpha_j\ge0,
&j\in I_{\mathrm{sat}},\\
y_j=0,&j\notin I_{\mathrm{sat}}
\end{array}
\right\}.
\tag{50}
\]

Then the **entire optimizer set** of (36) is

\[
\boxed{
\begin{aligned}
\operatorname{Opt}(\mathsf P_{\mathrm{depth3}})
=
\big\{y:\;&y\text{ feasible for (36)},\\
&y\in\mathscr R(z),\\
&Q(y-x^\star)=0,\\
&\underline f_i(y)=b_i
\quad\forall i:\lambda_i>0,\\
&\tau(R^2-\|y\|_2^2)=0
\big\}.
\end{aligned}
}
\tag{51}
\]

### Proof

By (49), a feasible \(y\) has the same objective value as \(x^\star\) if and only if each individual nonnegative summand vanishes.

For a nonsaturated group,

\[
w_j\|y_j\|_2-\langle z_j,y_j\rangle
\ge
(w_j-\|z_j\|_2)\|y_j\|_2.
\]

Since \(w_j-\|z_j\|_2>0\), vanishing requires \(y_j=0\).

For a saturated group,

\[
w_j\|y_j\|_2-\langle z_j,y_j\rangle=0
\]

is equality in Cauchy–Schwarz with the positive orientation. This is equivalent to

\[
y_j=\alpha_je_j,\qquad \alpha_j\ge0.
\]

The remaining summands vanish precisely under the other conditions in (51). Conversely, any feasible \(y\) satisfying those conditions makes the right-hand side of (49) zero.

This proves (51). ∎

### Exact uniqueness test

Therefore,

\[
\boxed{
x^\star\text{ is unique}
\iff
\text{the set on the right of (51) equals }\{x^\star\}.
}
\tag{52}
\]

A useful sufficient linear-algebra test is

\[
\boxed{
\left\{
h:
\begin{array}{l}
Ch=0,\quad Qh=0,\\
M_i h=0\quad(\lambda_i>0),\\
h_j=0\quad(j\notin I_{\mathrm{sat}}),\\
h_j\in\operatorname{span}(z_j)
\quad(j\in I_{\mathrm{sat}})
\end{array}
\right\}
=\{0\}.
}
\tag{53}
\]

It is only sufficient because the exact face also contains nonnegative-ray constraints and potentially restrictive inactive primal inequalities.

The equality-boundary counterexample in §2.1 is resolved by this critical-face criterion.

---

# 3.6 Theorem 6D.3 — Certifying actual minimum-cardinality support

**Classification: `PROVED_EXACT` for the exclusion implication.**

The preceding SOCP results certify optimality of a convex surrogate. They do not, by themselves, prove that \(S^\star\) is minimum-cardinality for the actual network.

We can close that logical gap by extending Track 6A–6B.

For a candidate competing support \(T\), define

\[
V_T=E_T\cap\mathcal N_{\mathrm{NL}},
\]

and let \(\Pi_T\) denote orthogonal projection onto \(V_T\).

For an arbitrary nonnegative multiplier \(\theta\in\mathbb R_+^m\), define

\[
H_\theta^+=\sum_i\theta_iH_i^+,
\]

\[
\kappa_T^+(\theta)
=
\|\Pi_T H_\theta^+\Pi_T\|_{\mathrm{op}}.
\]

If

\[
\boxed{
\theta^\top b
>
R\|\Pi_T M^\top\theta\|_2
+
\frac{R^2}{2}\kappa_T^+(\theta),
}
\tag{54}
\]

then **no actual nonlinear feasible edit** can be supported inside \(T\).

### Proof

Suppose that \(x\in V_T\cap B_R\) satisfies \(f_i(x)\ge b_i\) for all \(i\). Then by (35),

\[
\begin{aligned}
\theta^\top b
&\le\theta^\top f(x)\\
&\le
\langle M^\top\theta,x\rangle
+\frac12\langle x,H_\theta^+x\rangle\\
&=
\langle\Pi_T M^\top\theta,x\rangle
+\frac12
\langle x,\Pi_T H_\theta^+\Pi_Tx\rangle\\
&\le
R\|\Pi_T M^\top\theta\|_2
+\frac{R^2}{2}\kappa_T^+(\theta).
\end{aligned}
\]

This contradicts (54). ∎

### Corollary — End-to-end Depth-3 causal localization

Suppose:

1. \(x^\star\) is feasible for (36).
2. Its coupled certificate satisfies \(\rho_{\mathrm{CRI}}^{(3)}<1\).
3. For every \(T\ne S^\star\) with \(|T|\le|S^\star|\), there exists \(\theta_T\ge0\) satisfying (54).

Then:

\[
\boxed{
\mathscr S^\star=\{S^\star\}
}
\]

for the actual nonlinear network, and every optimizer of the coupled SOCP recovers exactly \(S^\star\).

If (45) also holds, the SOCP parameter vector is unique.

The proof is immediate from actual feasibility of \(x^\star\), exclusion of all competing supports of no larger cardinality, and Theorem 6D.1.

**Audit boundary:** The plus-sign curvature bound in (54) is essential. Showing that a competing support fails the conservative inner SOCP does not establish that it fails the true nonlinear constraints.

---

# 3.7 Theorem 6D.4 — Direct recovery for the actual nonconvex network

The previous results use a conservative SOCP. It is also possible to give a direct global recovery certificate for

\[
\boxed{
\begin{aligned}
\mathsf P_{\mathrm{true}}:\quad
\min_x\quad&P_w(x)\\
\mathrm{s.t.}\quad&f_i(x)\ge b_i,\\
&Cx=0,\qquad\|x\|_2\le R.
\end{aligned}
}
\tag{55}
\]

This program need not be convex.

**Classification: `PROVED_EXACT` for the sufficient recovery theorem.**

Suppose \(x^\star\) is feasible for (55), and let the true nonlinear stationarity score be

\[
z=Df(x^\star)^\top\lambda-C^\top\nu-\tau x^\star,
\tag{56}
\]

with nonnegative multipliers satisfying

\[
\lambda_i(f_i(x^\star)-b_i)=0,
\qquad
\tau(R^2-\|x^\star\|_2^2)=0.
\]

Assume

\[
z_j=w_j\frac{x_j^\star}{\|x_j^\star\|_2}
\quad(j\in S^\star),
\]

and

\[
\rho_{\mathrm{CRI,true}}^{(3)}
=
\max_{j\notin S^\star}\frac{\|z_j\|_2}{w_j}
<1.
\tag{57}
\]

Define the primal descent-direction set

\[
\begin{aligned}
\mathscr D(x^\star)=\{h:\;&Ch=0,\quad \|h\|_2=1,\\
&P_w'(x^\star;h)\le0,\\
&\langle x^\star,h\rangle\le0
\text{ if }\|x^\star\|_2=R\}.
\end{aligned}
\]

The directional derivative is explicitly

\[
P_w'(x^\star;h)
=
\sum_{j\in S^\star}
w_j
\left\langle
\frac{x_j^\star}{\|x_j^\star\|_2},h_j
\right\rangle
+
\sum_{j\notin S^\star}w_j\|h_j\|_2.
\tag{58}
\]

Set

\[
I_+=\{i:\lambda_i>0\}.
\]

Assume the active restricted Jacobian is injective:

\[
\boxed{
V_{S^\star}
\cap\bigcap_{i\in I_+}\ker Df_i(x^\star)
=\{0\}.
}
\tag{59}
\]

Define the restricted descent sharpness

\[
\boxed{
\Gamma=
\min_{h\in\mathscr D(x^\star)}
\max_{i\in I_+}\{-Df_i(x^\star)[h]\}.
}
\tag{60}
\]

When \(\mathscr D(x^\star)\) is empty, there is no nonzero feasible descent direction and uniqueness is immediate. For a nonzero \(x^\star\), the stationarity assumptions imply \(I_+\ne\varnothing\).

### Claim 1: Strict CRI plus restricted injectivity forces \(\Gamma>0\)

Suppose otherwise. By compactness of \(\mathscr D(x^\star)\), there exists \(h\in\mathscr D(x^\star)\) satisfying

\[
Df_i(x^\star)[h]\ge0
\quad\forall i\in I_+.
\]

Using (56)–(58),

\[
\begin{aligned}
P_w'(x^\star;h)
\ge{}&
\langle z,h\rangle+
(1-\rho_{\mathrm{CRI,true}}^{(3)})
\sum_{j\notin S^\star}w_j\|h_j\|_2\\
={}&
\lambda^\top Df(x^\star)[h]
-\tau\langle x^\star,h\rangle\\
&+
(1-\rho_{\mathrm{CRI,true}}^{(3)})
\sum_{j\notin S^\star}w_j\|h_j\|_2.
\end{aligned}
\]

The right-hand side is nonnegative.

But \(P_w'(x^\star;h)\le0\), so every nonnegative term must vanish.

Strict CRI forces

\[
h_j=0\qquad(j\notin S^\star).
\]

Positive active multipliers force

\[
Df_i(x^\star)[h]=0
\qquad(i\in I_+).
\]

Hence \(h\) belongs to the intersection in (59), contradicting \(\|h\|_2=1\).

Thus \(\Gamma>0\). ∎

### Claim 2: Quantitative exclusion of all nonlinear competitors

Let

\[
L_{\max,+}
=
\max_{i\in I_+}\|H_i^+\|_{\mathrm{op}}.
\]

Every feasible \(y\ne x^\star\) satisfying

\[
P_w(y)\le P_w(x^\star)
\]

must obey

\[
\boxed{
L_{\max,+}\|y-x^\star\|_2\ge2\Gamma.
}
\tag{61}
\]

#### Proof

Write

\[
t=\|y-x^\star\|_2>0,
\qquad
h=\frac{y-x^\star}{t}.
\]

Convexity of \(P_w\) implies

\[
P_w'(x^\star;h)\le0.
\]

The linear equality and trust-region conditions imply \(h\in\mathscr D(x^\star)\).

By the definition of \(\Gamma\), some \(i\in I_+\) satisfies

\[
Df_i(x^\star)[h]\le-\Gamma.
\]

Since \(i\in I_+\),

\[
f_i(x^\star)=b_i.
\]

Using the upper Taylor inequality from (34),

\[
\begin{aligned}
0
&\le f_i(y)-f_i(x^\star)\\
&\le
tDf_i(x^\star)[h]
+\frac{t^2}{2}\langle h,H_i^+h\rangle\\
&\le
-\Gamma t+\frac{L_{\max,+}}{2}t^2.
\end{aligned}
\]

Divide by \(t>0\). This proves (61). ∎

### Global nonconvex recovery theorem

Since every feasible point lies in \(B_R\),

\[
\|y-x^\star\|_2\le R+\|x^\star\|_2.
\]

Consequently,

\[
\boxed{
L_{\max,+}(R+\|x^\star\|_2)<2\Gamma
\quad\Longrightarrow\quad
x^\star\text{ uniquely solves }\mathsf P_{\mathrm{true}}.
}
\tag{62}
\]

This is an explicit **restricted sharpness versus coupled curvature** condition.

A simpler but more conservative sufficient condition is

\[
\boxed{L_{\max,+}R<\Gamma.}
\tag{63}
\]

Unlike a global Lagrangian convexity requirement, this theorem can certify an interior solution even when the true bilinear Hessian is indefinite.

That makes it particularly relevant to joint multilayer editing.

---

# 3.8 Exact rational two-layer recovery fixture

The following example demonstrates that the coupled theorem is nonvacuous.

Take

\[
x=(u,v,t)\in\mathbb R^3,
\]

with scalar neuron groups, weights

\[
w=(2,1,3),
\qquad R=\frac1{40}.
\]

Consider a depth-3 network with scalar input \(\xi=1\),

\[
W_1(u)=1+u,
\]

\[
W_2(v,t)=
\begin{pmatrix}
1+v\\1+t
\end{pmatrix},
\qquad W_3=I_2.
\]

Both ReLU masks are identically active on \(B_R\).

The two output differences are

\[
f_1(u,v,t)=u+v+uv,
\]

\[
f_2(u,v,t)=u+t+ut.
\]

Set

\[
b_1=\frac{151}{5000},
\qquad
b_2=\frac1{50}.
\]

The candidate is

\[
\boxed{
x^\star=
\left(\frac1{50},\frac1{100},0\right).
}
\]

Both constraints are active:

\[
f_1(x^\star)=\frac{151}{5000},
\qquad
f_2(x^\star)=\frac1{50}.
\]

The candidate is strictly inside the trust region because

\[
\|x^\star\|_2^2
=
\frac1{2000}
<
\frac1{1600}=R^2.
\]

The Jacobian at the candidate is

\[
Df(x^\star)=
\begin{pmatrix}
101/100&51/50&0\\
1&0&51/50
\end{pmatrix}.
\]

Choose

\[
\lambda=
\left(\frac{50}{51},\frac{103}{102}\right),
\qquad
\tau=0.
\]

Then

\[
Df(x^\star)^\top\lambda
=
\left(
2,\;
1,\;
\frac{103}{100}
\right).
\]

The first two entries satisfy exact active-group stationarity, and

\[
\boxed{
\rho_{\mathrm{CRI,true}}^{(3)}
=
\frac{103}{300}
<1.
}
\]

Both row Hessians have spectral norm \(1\).

To bound \(\Gamma\), write a normalized candidate descent direction as \(h=(a,d,e)\). Its objective descent condition is

\[
2a+d+3|e|\le0.
\]

Let

\[
\zeta=
\max\left\{
0,\;
-\frac{101}{100}a-\frac{51}{50}d,\;
-a-\frac{51}{50}e
\right\}.
\]

The first response inequality and objective descent imply

\[
103a+306|e|\le100\zeta.
\]

The second response inequality implies

\[
a\ge-\zeta-\frac{51}{50}e.
\]

Combining them gives

\[
|e|\le2\zeta,
\qquad |a|\le4\zeta,
\qquad |d|\le8\zeta.
\]

Consequently,

\[
1=\|h\|_2
\le\sqrt{84}\,\zeta
<10\zeta.
\]

Therefore

\[
\Gamma\ge\frac1{10}.
\]

The curvature threshold satisfies

\[
L_{\max,+}(R+\|x^\star\|_2)
\le2R=\frac1{20}<\frac15\le2\Gamma.
\]

Theorem 6D.4 proves that \(x^\star\) is the unique optimizer of the actual nonconvex weighted group-norm program.

Furthermore, a support omitting \(u\) or \(v\) satisfies

\[
f_1\le R=\frac1{40}
<
\frac{151}{5000}=b_1.
\]

Hence every feasible edit must use both groups.

Thus the actual minimum-cardinality support is uniquely

\[
\boxed{S^\star=\{u,v\}.}
\]

This fixture has genuine nonzero cross-layer Hessian coupling, exact rational data, and an inactive third neuron group.

### The conservative SOCP recovers the same support

Taking \(H_1^-=H_2^-=I_3\), the lower responses are

\[
\underline f_1=u+v-\frac12(u^2+v^2+t^2),
\]

\[
\underline f_2=u+t-\frac12(u^2+v^2+t^2).
\]

Define

\[
\bar v=b_1-b_2=\frac{51}{5000},
\qquad
\bar t=0,
\]

\[
\bar u=
1-\sqrt{1-2b_2-\bar v^2}.
\]

Both conservative constraints are active at \(\bar x=(\bar u,\bar v,0)\), and \(\|\bar x\|_2<R\).

Set

\[
\Lambda=\frac{2}{1-\bar u},
\qquad
\bar\lambda_1=1+\Lambda\bar v,
\qquad
\bar\lambda_2=\Lambda-\bar\lambda_1.
\]

These multipliers are positive, and the coupled dual score is

\[
\bar z=(2,1,\bar\lambda_2).
\]

Since \(0<\bar\lambda_2<3\),

\[
\rho_{\mathrm{CRI}}^{(3)}<1.
\]

Also,

\[
Q=\Lambda I_3\succ0.
\]

Theorem 6D.1 proves unique recovery by the conservative SOCP as well.

The two optimal parameter vectors differ, but their support is exactly the same:

\[
\boxed{
\operatorname{supp}_G(\bar x)
=
\operatorname{supp}_G(x^\star)
=
\{u,v\}.
}
\]

---

# 4. FRONTIER B(ii) — Exact superposition and partial identifiability

## 4.1 Three different notions of ambiguity

These must be separated before defining a superposition cluster.

| Notion | Mathematical question |
|---|---|
| **Causal ambiguity** | Are there distinct minimum-cardinality supports satisfying the actual intervention constraints? |
| **Convex optimization ambiguity** | Are there multiple optimal parameter vectors or supports of the group-norm SOCP? |
| **Relaxation failure** | Does the convex optimizer use a different support from the minimum-cardinality causal support? |

Only the first is intrinsically an information-identifiability obstruction.

In particular,

\[
\rho_{\mathrm{CRI}}>1
\]

does not imply that the minimal causal support is unidentifiable. It can instead indicate that the convex objective prefers a more distributed representation.

We will establish exact criteria for all three situations.

---

# 4.2 Theorem 6E — Exact restricted block-coherence characterization

**Classification: `PROVED_EXACT`.**

First consider the equality-observation model

\[
Ax=b,\qquad Cx=0.
\tag{64}
\]

This includes a linearized intervention dictionary with exact measurements and non-leakage constraints.

For a group support \(S\), define

\[
V_S=E_S\cap\ker C,
\qquad
U_S=A(V_S).
\tag{65}
\]

Let \(P_S\) be orthogonal projection onto \(U_S\).

The spaces \(U_S\), rather than the raw column spaces of \(A_S\), are the correct objects for the cone-restricted problem.

Indeed, a raw group direction forbidden by the non-leakage constraint cannot generate an observational ambiguity.

---

## 4.2.1 Conditional block coherence for overlapping supports

Given distinct supports \(S,T\), write

\[
I=S\cap T,
\]

and define the residual spaces

\[
\widehat U_{S\mid I}=U_S\cap U_I^\perp,
\]

\[
\widehat U_{T\mid I}=U_T\cap U_I^\perp.
\]

Define their conditional block coherence by

\[
\boxed{
\mu_{\mathrm{blk}}(S,T\mid I)
=
\left\|
P_{\widehat U_{S\mid I}}
P_{\widehat U_{T\mid I}}
\right\|_{\mathrm{op}}.
}
\tag{66}
\]

If either residual space is zero, set the coherence to zero.

This is the cosine of the smallest principal angle between the two residual spaces.

### Lemma 6E.1 — Exact exchange obstruction

\[
\boxed{
\mu_{\mathrm{blk}}(S,T\mid I)=1
\iff
U_S\cap U_T\supsetneq U_I.
}
\tag{67}
\]

### Proof

Suppose the coherence is one. Finite dimensionality implies that the operator norm is attained.

Thus there is a unit vector \(v\in\widehat U_{T\mid I}\) satisfying

\[
\|P_{\widehat U_{S\mid I}}v\|_2=1.
\]

An orthogonal projection preserves the norm only for vectors already in its range. Therefore,

\[
v\in\widehat U_{S\mid I}\cap\widehat U_{T\mid I}.
\]

This gives a nonzero element of \(U_S\cap U_T\) orthogonal to \(U_I\).

Conversely, suppose

\[
y\in(U_S\cap U_T)\setminus U_I.
\]

Because \(U_I\subseteq U_S\cap U_T\),

\[
v=y-P_{U_I}y
\]

is nonzero and belongs to both residual spaces. Normalizing \(v\) produces a common unit vector, proving coherence one. ∎

The conditioning on \(I\) is important. Without it, two supports sharing one informative group can have raw block coherence one even when their nonshared groups are completely distinguishable.

---

## 4.2.2 Exact theorem for competing minimum-cardinality supports

For a nonzero observation \(b\), define

\[
k^\star(b)=\min\{|S|:b\in U_S\},
\]

\[
\mathscr S^\star(b)
=
\{S:|S|=k^\star(b),\ b\in U_S\}.
\]

For now, amplitudes are unrestricted; the finite-radius version follows in §4.3.

Let \(S\ne T\), where

\[
|S|=|T|=k.
\]

Set

\[
W_{S,T}=U_S\cap U_T.
\]

### Theorem 6E.2

There exists a nonzero observation \(b\) for which \(S\) and \(T\) are both minimum-cardinality supports if and only if

\[
\boxed{
\begin{aligned}
&\mu_{\mathrm{blk}}(S,T\mid S\cap T)=1,\\
&\forall D,\quad |D|<k,\quad D\ne S\cap T
\Longrightarrow W_{S,T}\not\subseteq U_D.
\end{aligned}
}
\tag{68}
\]

The second condition is indispensable: two \(k\)-group spaces can intersect entirely inside a different lower-cardinality support space.

### Proof — Necessity

Suppose \(b\ne0\) has both \(S,T\in\mathscr S^\star(b)\).

Then

\[
b\in W_{S,T}.
\]

For every \(D\) with \(|D|<k\),

\[
b\notin U_D.
\]

In particular, \(b\notin U_{S\cap T}\), because \(S\ne T\) and both have cardinality \(k\).

Thus

\[
U_S\cap U_T\supsetneq U_{S\cap T}.
\]

Lemma 6E.1 gives conditional coherence one.

Also, no lower-cardinality \(U_D\) can contain all of \(W_{S,T}\), since that would imply \(b\in U_D\).

### Proof — Sufficiency

The conditions imply that

\[
W_{S,T}\not\subseteq U_D
\qquad
\forall D:\ |D|<k,
\]

including \(D=S\cap T\).

Hence every

\[
W_{S,T}\cap U_D
\]

is a proper linear subspace of \(W_{S,T}\).

A finite-dimensional real vector space cannot be covered by finitely many proper linear subspaces.

For completeness, prove this auxiliary fact inductively. Given proper subspaces \(L_1,\ldots,L_n\), choose \(x\) outside the first \(n-1\) by induction and choose \(y\notin L_n\). The affine line \(x+ty\) is not contained in any \(L_j\), so each \(L_j\) intersects it in at most one point. Choose \(t\) outside the finite set of forbidden values.

Apply the fact to obtain

\[
b\in W_{S,T}
\setminus
\bigcup_{|D|<k}U_D.
\]

Because \(U_\varnothing=\{0\}\), this \(b\) is nonzero.

It is representable on both \(S\) and \(T\), but on no support of smaller cardinality. Consequently,

\[
S,T\in\mathscr S^\star(b).
\]

∎

---

## 4.2.3 Uniform support identifiability criterion

For a desired sparsity order \(k_{\max}\), define the ambiguity relation on supports:

\[
S\bowtie T
\]

if \(S\ne T\), \(|S|=|T|\le k_{\max}\), and (68) holds.

Then:

\[
\boxed{
\begin{aligned}
&\text{Every nonzero observation admitting a representation}\\
&\text{with at most }k_{\max}\text{ groups has a unique}\\
&\text{minimum-cardinality support}\\
&\iff\text{there are no pairs }S\bowtie T.
\end{aligned}
}
\tag{69}
\]

The proof is both directions of Theorem 6E.2.

Unlike a scalar mutual-coherence threshold, (69) is an exact criterion.

The price is combinatorial support enumeration.

---

# 4.3 Theorem 6E.3 — Exact finite-trust-radius superposition criterion

Track 6 uses a finite radius \(R_{\mathrm{ball}}\). This changes the structural identifiability problem.

For \(b\in U_S\), define the minimum required edit norm

\[
n_S(b)=
\min\{\|x\|_2:x\in V_S,\ Ax=b\}.
\]

Set \(n_S(b)=+\infty\) when \(b\notin U_S\).

If \(Q_S\) is an orthonormal basis matrix for \(V_S\), then

\[
\boxed{
n_S(b)=\|(AQ_S)^\dagger b\|_2
\quad\text{when }b\in\operatorname{range}(AQ_S).
}
\tag{70}
\]

This follows because \(x=Q_Sz\) preserves the Euclidean norm and the Moore–Penrose solution is the minimum-norm solution.

For fixed \(b\), the exact finite-radius criterion is simply

\[
b\text{ is feasible on }S
\iff
b\in U_S,\quad n_S(b)\le R.
\tag{71}
\]

But for uniform ambiguity there is a useful exact ratio.

For \(|S|=|T|=k\), define

\[
\boxed{
\mathfrak A_R(S,T)
=
\sup_{\substack{0\ne b\in U_S\cap U_T}}
\frac{\displaystyle\min_{|D|<k}n_D(b)}
{\max\{n_S(b),n_T(b)\}}.
}
\tag{72}
\]

Interpret the supremum over an empty set as zero.

The subscript emphasizes the finite-radius model, although the ratio itself is homogeneous and independent of the particular positive value of \(R\).

### Theorem

For any \(R>0\),

\[
\boxed{
\begin{aligned}
&S,T\text{ are both minimum-cardinality feasible supports}\\
&\text{for some nonzero observation at radius }R\\
&\iff \mathfrak A_R(S,T)>1.
\end{aligned}
}
\tag{73}
\]

### Proof

If \(S,T\) are both minimal at observation \(b\), then

\[
\max\{n_S(b),n_T(b)\}\le R
<
\min_{|D|<k}n_D(b).
\]

The ratio is strictly greater than one.

Conversely, if the supremum is greater than one, there exists \(b\ne0\) such that

\[
M=\max\{n_S(b),n_T(b)\}
<
\min_{|D|<k}n_D(b).
\]

Because \(b\ne0\), we have \(M>0\).

Scale the observation by defining

\[
\widetilde b=\frac{R}{M}b.
\]

Minimum representation norms are positively homogeneous:

\[
n_D(\alpha b)=\alpha n_D(b)
\qquad(\alpha>0).
\]

Therefore,

\[
\max\{n_S(\widetilde b),n_T(\widetilde b)\}=R,
\]

while every smaller support has required norm strictly greater than \(R\).

Thus \(S\) and \(T\) are both minimum-cardinality feasible supports for \(\widetilde b\). ∎

### Why this refinement matters

With finite edit budgets, a common smaller support can represent a response algebraically but require too much parameter norm.

Consequently,

\[
U_S\cap U_T=U_{S\cap T}
\]

does not by itself rule out finite-budget ambiguity.

The correct finite-budget obstruction is (73), not merely the unbounded structural coherence test.

---

# 4.4 Theorem 6E.4 — Exact Depth-3 nonlinear restricted-support oracle

We now return to the actual coupled model, including both LoRA factor pairs.

An exact linear block-coherence test cannot simply be applied to \(Df(0)\) and declared valid for the nonlinear network. The higher-degree terms can create or remove support collisions.

However, the particular multilinear structure permits an exact conditional reduction.

**Classification: `PROVED_EXACT`.**

## Construction

Choose a linear subspace \(Z\) of the parameter space on which the network is affine when the complementary parameters are fixed.

For example:

- For two affine layer edits, let \(Z\) consist of second-layer parameter changes.
- For joint LoRA, let \(Z\) consist of changes to \(\Delta B_2\), with \(\Delta A_2\) and all first-layer parameters fixed.

Given support \(T\), define

\[
Z_T=Z\cap V_T,
\]

\[
D_T=V_T\cap Z_T^\perp.
\]

Then

\[
V_T=D_T\oplus Z_T
\]

orthogonally, including when \(C\) couples multiple groups or layers.

Every permitted edit on \(T\) has a unique representation

\[
x=d+z,\qquad d\in D_T,\quad z\in Z_T.
\]

Inside a fixed activation region, the response is affine in \(z\):

\[
\boxed{
f_i(d+z)=f_i(d)+\langle a_{i,T}(d),z\rangle,
}
\tag{74}
\]

where

\[
a_{i,T}(d)=\Pi_{Z_T}\nabla f_i(d).
\]

For fixed \(d\) with \(\|d\|_2\le R\), define the remaining radius

\[
r(d)=\sqrt{R^2-\|d\|_2^2}.
\]

The conditional block Gram matrix is

\[
\boxed{
G_T(d)_{ij}
=
\langle a_{i,T}(d),a_{j,T}(d)\rangle.
}
\tag{75}
\]

Let

\[
\Delta_m=\{\lambda\ge0:\mathbf1^\top\lambda=1\},
\]

assuming at least one response row.

Define the exact support score

\[
\boxed{
\begin{aligned}
\eta_T^{(3)}
=
\max_{\substack{d\in D_T\\\|d\|_2\le R}}
\min_{\lambda\in\Delta_m}
\Big[
&\lambda^\top(f(d)-b)\\
&+
\sqrt{R^2-\|d\|_2^2}
\sqrt{\lambda^\top G_T(d)\lambda}
\Big].
\end{aligned}
}
\tag{76}
\]

### Theorem

\[
\boxed{
\exists x\in V_T\cap B_R:\ f(x)\ge b
\iff
\eta_T^{(3)}\ge0.
}
\tag{77}
\]

This is an exact nonlinear support-feasibility criterion.

It does not interchange the outer nonconvex optimization over \(d\) with the inner dual minimization.

---

## Proof

Fix \(d\in D_T\cap B_R\).

By orthogonality,

\[
\|d+z\|_2^2=\|d\|_2^2+\|z\|_2^2,
\]

so the admissible \(z\) satisfy exactly

\[
z\in Z_T,\qquad \|z\|_2\le r(d).
\]

Let \(A_{T,d}:Z_T\to\mathbb R^m\) denote the linear map with rows \(a_{i,T}(d)\).

The set of attainable residual vectors for this fixed \(d\) is

\[
K_d=
\left\{
f(d)-b+A_{T,d}z:
z\in Z_T,\ \|z\|_2\le r(d)
\right\}.
\]

It is compact and convex.

For fixed \(d\), feasibility is equivalent to

\[
K_d\cap\mathbb R_+^m\ne\varnothing.
\tag{78}
\]

If (78) holds, then for every \(\lambda\in\Delta_m\),

\[
\max_{q\in K_d}\lambda^\top q\ge0.
\]

Conversely, suppose (78) fails. Since \(K_d\) is compact and the nonnegative orthant is closed, their distance is positive and attained at a pair \(p\in K_d\), \(q\in\mathbb R_+^m\).

Set

\[
\lambda_0=q-p.
\]

The projection characterization gives

\[
\sup_{v\in K_d}\lambda_0^\top v
\le \lambda_0^\top p.
\]

Because \(q\) is the projection of \(p\) onto the nonnegative orthant,

\[
\lambda_0\ge0,\qquad
\lambda_0^\top q=0.
\]

Therefore,

\[
\lambda_0^\top p
=
\lambda_0^\top(q-\lambda_0)
=
-\|\lambda_0\|_2^2<0.
\]

Normalize \(\lambda_0\) by its positive coordinate sum to obtain \(\lambda\in\Delta_m\) satisfying

\[
\max_{v\in K_d}\lambda^\top v<0.
\]

Hence

\[
K_d\cap\mathbb R_+^m\ne\varnothing
\iff
\min_{\lambda\in\Delta_m}
\max_{v\in K_d}\lambda^\top v\ge0.
\tag{79}
\]

The inner maximization is explicit:

\[
\begin{aligned}
\max_{v\in K_d}\lambda^\top v
&=
\lambda^\top(f(d)-b)
+
r(d)\|A_{T,d}^\top\lambda\|_2\\
&=
\lambda^\top(f(d)-b)
+
r(d)\sqrt{\lambda^\top G_T(d)\lambda}.
\end{aligned}
\]

Finally, vary \(d\) over the compact domain \(D_T\cap B_R\). The fixed-gate polynomial model makes the displayed dual expression continuous, and minimizing over the compact simplex preserves continuity of the optimal value.

The outer maximum is therefore attained.

There exists a feasible \(d\) if and only if the maximum is nonnegative, proving (77). ∎

---

## 4.4.1 Exact extension when the second-layer ReLU gates can switch

The preceding argument does not require a globally certified activation region if we are willing to enumerate activation masks.

Fix \(d\) and choose a binary second-layer activation mask assignment \(\sigma\) for all probes.

Because the first-layer hidden activations are fixed at this stage, the second-layer preactivations are affine in \(z\):

\[
p(d,z)=p_0(d)+P(d)z.
\]

For each mask coordinate impose

\[
\begin{cases}
p_a(d,z)\ge0,&\sigma_a=1,\\
-p_a(d,z)\ge0,&\sigma_a=0.
\end{cases}
\]

On this mask cell, the output constraints are also affine in \(z\).

Append the gate-sign inequalities to the row system in (74). Let the corresponding conditional score be \(\eta_{T,\sigma}^{(3)}\), with the affine intercept evaluated using that mask formula.

Then

\[
\boxed{
T\text{ is feasible}
\iff
\max_\sigma\eta_{T,\sigma}^{(3)}\ge0.
}
\tag{80}
\]

Every genuine ReLU output has at least one consistent mask. Conversely, every mask-consistent solution computes the genuine ReLU output. A zero preactivation causes no difficulty because both masks give the same zero ReLU value there.

The result is exact, including gate switching, but can require exponentially many mask assignments.

The outer optimization over \(d\) also remains generally nonconvex.

**This is an exact characterization, not a polynomial-time recovery algorithm.**

---

## 4.4.2 Exact nonlinear support family

Using either (76) or its mask-enumerated version, define

\[
k^\star
=
\min\{|T|:\eta_T^{(3)}\ge0\}.
\]

Then

\[
\boxed{
\mathscr S^\star
=
\{T:|T|=k^\star,\ \eta_T^{(3)}\ge0\}.
}
\tag{81}
\]

To see why these are actual supports, rather than merely support supersets, suppose a \(k^\star\)-element set \(T\) admits a feasible \(x\) having strict support \(S\subsetneq T\). Then \(|S|<k^\star\), contradicting the definition of \(k^\star\).

Thus (81) identifies precisely the family of minimum-cardinality causal supports.

For inclusion-minimal rather than cardinality-minimal support, replace the cardinality filter by

\[
\eta_T^{(3)}\ge0,\qquad
\eta_D^{(3)}<0\quad\forall D\subsetneq T.
\]

The quotient-support theory below works with either family.

---

# 5. Theorem 6F — Minimal identifiable superposition clusters

## 5.1 Definition of an identifiable quotient

Let \(\mathscr A\) be a nonempty family of possible nonempty supports.

Depending on the audit objective, take:

\[
\mathscr A=\mathscr S^\star
\]

for genuine causal identifiability, or

\[
\mathscr A=
\{\operatorname{supp}_G(y):
y\in\operatorname{Opt}(\mathsf P_{\mathrm{depth3}})\}
\]

for convex-optimizer identifiability.

To require agreement between the causal problem and its convex relaxation, take their union.

Define the potentially active group universe

\[
U=\bigcup_{S\in\mathscr A}S.
\]

Groups outside \(U\) are guaranteed inactive relative to the specified family.

Let \(\mathcal P\) be a partition of \(U\). Its elements are candidate superposition clusters.

Define quotient support by

\[
\boxed{
\pi_{\mathcal P}(S)
=
\{B\in\mathcal P:B\cap S\ne\varnothing\}.
}
\tag{82}
\]

A partition is identifiable if

\[
\pi_{\mathcal P}(S)=\pi_{\mathcal P}(T)
\qquad
\forall S,T\in\mathscr A.
\tag{83}
\]

This definition records whether a cluster is active. It does not assert that the individual neuron identities, activation magnitudes, or numbers of active neurons inside that cluster are identifiable.

---

## 5.2 Exact identifiable-cluster theorem

**Classification: `PROVED_EXACT`.**

Define the hitting predicate

\[
\mathsf{Hit}_{\mathscr A}(B)
\iff
\forall S\in\mathscr A,\quad B\cap S\ne\varnothing.
\]

### Theorem 6F.1

For any partition \(\mathcal P\) of \(U\),

\[
\boxed{
\mathcal P\text{ is identifiable}
\iff
\forall B\in\mathcal P,\quad
\mathsf{Hit}_{\mathscr A}(B).
}
\tag{84}
\]

### Proof

Suppose \(\mathcal P\) is identifiable.

Fix \(B\in\mathcal P\). Because \(B\ne\varnothing\) and \(B\subseteq U\), some support \(S\in\mathscr A\) intersects \(B\).

Thus \(B\in\pi_{\mathcal P}(S)\).

Identifiability implies

\[
B\in\pi_{\mathcal P}(T)
\qquad\forall T\in\mathscr A.
\]

Hence \(B\) hits every support.

Conversely, if every block hits every support, then

\[
\pi_{\mathcal P}(S)=\mathcal P
\qquad\forall S\in\mathscr A.
\]

Thus the quotient support is invariant. ∎

---

## Theorem 6F.2 — Exact possible cluster containing a specified neuron

Let \(B\subseteq U\) be nonempty.

Then \(B\) occurs as a block in at least one identifiable quotient partition if and only if

\[
\boxed{
\mathsf{Hit}_{\mathscr A}(B)
\quad\land\quad
\left[
B=U
\ \lor\
\mathsf{Hit}_{\mathscr A}(U\setminus B)
\right].
}
\tag{85}
\]

### Proof

If \(B\) is a block of an identifiable partition, it hits every support by Theorem 6F.1.

If another block exists, that block also hits every support and is contained in \(U\setminus B\). Therefore the complement hits every support.

Conversely, if \(B=U\), the one-block partition is identifiable.

Otherwise both \(B\) and \(U\setminus B\) hit every support, so

\[
\mathcal P=\{B,U\setminus B\}
\]

is an identifiable partition containing \(B\). ∎

Consequently, the complete family of inclusion-minimal admissible clusters containing neuron \(j\in U\) is

\[
\boxed{
\begin{aligned}
\mathfrak C_{\min}(j)
=
\min_{\subseteq}\big\{
B\subseteq U:\;&j\in B,\\
&\mathsf{Hit}_{\mathscr A}(B),\\
&B=U\ \lor\
\mathsf{Hit}_{\mathscr A}(U\setminus B)
\big\}.
\end{aligned}
}
\tag{86}
\]

Here \(\min_{\subseteq}\) denotes the set of inclusion-minimal members, not an arbitrarily selected single member.

This is the requested exact local minimal-cluster characterization.

For the actual nonlinear causal support family, the hitting test can be evaluated using (81):

\[
\boxed{
\mathsf{Hit}_{\mathscr S^\star}(B)
\iff
\not\exists T\subseteq U\setminus B:
|T|=k^\star,\quad \eta_T^{(3)}\ge0.
}
\tag{87}
\]

Thus the nonlinear restricted-support oracle and the quotient theorem compose directly.

---

# 5.3 Theorem 6F.3 — Existence of a unique finest identifiable quotient

The phrase “the minimal identifiable superposition cluster” implicitly assumes a unique finest quotient exists.

This assumption is false in general.

Nevertheless, there is an exact test for when the unique finest quotient exists.

Define a relation on \(U\):

\[
\boxed{
\begin{aligned}
j\sim_{\mathscr A}k
\iff
\forall B\subseteq U,\quad
&\mathsf{Hit}_{\mathscr A}(B)
\land
\mathsf{Hit}_{\mathscr A}(U\setminus B)\\
&\Longrightarrow
(j\in B\iff k\in B).
\end{aligned}
}
\tag{88}
\]

In words, \(j\sim_{\mathscr A}k\) means that **no identifiable bipartition separates the two neurons**.

This is an equivalence relation: reflexivity and symmetry are immediate, and transitivity follows by transitivity of the membership equivalences for every valid bipartition.

Write

\[
[j]_{\mathscr A}
=
\{k\in U:j\sim_{\mathscr A}k\}.
\]

### Theorem

A unique finest identifiable partition exists if and only if

\[
\boxed{
\forall j\in U,\qquad
\mathsf{Hit}_{\mathscr A}([j]_{\mathscr A}).
}
\tag{89}
\]

When it exists, it is exactly

\[
\boxed{
\mathcal P_{\mathrm{finest}}
=
U/{\sim_{\mathscr A}}.
}
\tag{90}
\]

### Proof

First observe that two neurons can be separated by some identifiable partition if and only if they can be separated by an identifiable bipartition.

The reverse implication is immediate.

For the forward implication, suppose an identifiable partition separates \(j\) and \(k\). Let \(B\) be its block containing \(j\). By (85), both \(B\) and \(U\setminus B\) hit every support. Thus \(\{B,U\setminus B\}\) is an identifiable bipartition separating \(j\) from \(k\).

Consequently,

\[
j\sim_{\mathscr A}k
\]

if and only if every identifiable partition places \(j\) and \(k\) together.

Therefore every equivalence class \([j]_{\mathscr A}\) lies inside a block of any identifiable partition. The equivalence-class partition is the common refinement of all identifiable partitions.

If every equivalence class hits every support, Theorem 6F.1 makes this common refinement identifiable. Since it refines every identifiable partition, it is the finest one.

Conversely, suppose a finest identifiable partition \(\mathcal P^\star\) exists.

If \(j\sim_{\mathscr A}k\), then \(\mathcal P^\star\) must place them together.

If \(j\not\sim_{\mathscr A}k\), some identifiable partition separates them. Since \(\mathcal P^\star\) refines that partition, it must also separate them.

Thus the blocks of \(\mathcal P^\star\) are exactly the equivalence classes of \(\sim_{\mathscr A}\). By Theorem 6F.1 they all hit every support.

This proves (89)–(90). ∎

---

## 5.4 Uniform, observation-independent block quotient

For the unbounded linear equality model of §4.2, let \(\mathcal P\) be a partition of the complete group universe.

Then \(\mathcal P\) identifies the quotient support of every observation whose minimum support has cardinality at most \(k_{\max}\) if and only if

\[
\boxed{
\forall S\bowtie T,\qquad
\pi_{\mathcal P}(S)=\pi_{\mathcal P}(T).
}
\tag{91}
\]

Here the relation \(S\bowtie T\) is computed exactly by (68).

For a finite-radius linear model, replace (68) by

\[
\mathfrak A_R(S,T)>1.
\]

The proof follows directly from the corresponding existence characterization for competing minimal supports.

### Particularly clean case: \(k_{\max}=1\)

Construct the graph with one vertex per group and an edge \(j\leftrightarrow k\) whenever

\[
U_{\{j\}}\cap U_{\{k\}}\ne\{0\}.
\]

Equivalently,

\[
\mu_{\mathrm{blk}}(\{j\},\{k\}\mid\varnothing)=1.
\]

For uniform singleton identifiability, the unique finest quotient is exactly the graph's connected-component partition, with structurally inactive groups left separate.

Every edge forces both endpoints into the same quotient block, because some nonzero observation can be generated by either singleton.

Conversely, every pair of competing singleton supports corresponds to an edge, hence they appear in the same connected component.

For \(k_{\max}>1\), this singleton graph is generally insufficient. Higher-order support exchanges must also be checked using (91).

---

# 5.5 Exact quotient identifiability of convex SOCP optimizers

For the convex program (36), the optimizer-face theorem provides a useful computational simplification.

Assume a full dual certificate with \(\rho_{\mathrm{CRI}}^{(3)}\le1\) is available at some optimum.

From (51), every optimizer has the form

\[
y_j=
\begin{cases}
\alpha_je_j,&j\in I_{\mathrm{sat}},\\
0,&j\notin I_{\mathrm{sat}},
\end{cases}
\qquad \alpha_j\ge0.
\]

Let \(\mathscr T_{\mathrm{opt}}\) denote the feasible set of amplitude vectors \(\alpha\) producing optimizers.

This set is convex and compact. Its constraints can be represented by the original SOCP constraints, the optimal objective bound, and the exposed-ray constraints.

The possible group universe is

\[
\boxed{
U_{\mathrm{opt}}
=
\left\{
j:\max_{\alpha\in\mathscr T_{\mathrm{opt}}}\alpha_j>0
\right\}.
}
\tag{92}
\]

For a candidate cluster \(B\subseteq U_{\mathrm{opt}}\),

\[
\boxed{
\mathsf{Hit}_{\mathrm{opt}}(B)
\iff
\min_{\alpha\in\mathscr T_{\mathrm{opt}}}
\sum_{j\in B}\alpha_j>0.
}
\tag{93}
\]

### Proof

Because all amplitudes are nonnegative, an optimizer omits every group in \(B\) if and only if

\[
\sum_{j\in B}\alpha_j=0.
\]

Compactness ensures that the minimum is attained. Therefore the minimum is positive precisely when no optimizer omits \(B\). ∎

Both (92) and (93) require only auxiliary convex optimization problems.

Even without an exposed-face certificate, guaranteed-active clusters can be tested by asking whether the original SOCP with optimal objective bound remains feasible after imposing

\[
y_j=0\qquad(j\in B).
\]

Infeasibility is exactly the forced-cluster condition.

This is substantially more informative than interpreting every saturated dual group as necessarily active.

---

# 5.6 Explicit counterexample A — CRI \(=3.2\) but unique causal support

**Classification: `EXPLICIT_COUNTEREXAMPLE`.**

Let

\[
A=
\begin{pmatrix}
1&16/5&16/5\\
0&1&-1
\end{pmatrix},
\qquad
b=
\begin{pmatrix}1\\0\end{pmatrix}.
\]

Use three scalar groups with unit weights and \(R=2\).

The exact observation equations are

\[
x_0+\frac{16}{5}(x_1+x_2)=1,
\]

\[
x_1-x_2=0.
\]

The only feasible singleton support is

\[
S^\star=\{0\},
\]

with

\[
x^\star=(1,0,0).
\]

Neither column 1 nor column 2 alone can generate \(b\). Therefore the minimum-cardinality support is uniquely identifiable.

At \(x^\star\), dual stationarity requires the first dual coordinate to equal \(1\). Writing the second coordinate as \(\nu\), the off-support scores are

\[
\frac{16}{5}+\nu,\qquad
\frac{16}{5}-\nu.
\]

Thus even the best restricted dual ratio is

\[
\boxed{
\inf_{\nu\in\mathbb R}
\max\left\{
\left|\frac{16}{5}+\nu\right|,
\left|\frac{16}{5}-\nu\right|
\right\}
=
\frac{16}{5}=3.2.
}
\]

However, the convex program has the alternative feasible point

\[
\widehat x=
\left(0,\frac5{32},\frac5{32}\right),
\]

with objective

\[
\|\widehat x\|_1=\frac5{16}<1.
\]

In fact it is the unique \(\ell_1\) optimizer. Since \(x_1=x_2=t\), the objective becomes

\[
\left|1-\frac{32}{5}t\right|+2|t|,
\]

which is uniquely minimized at \(t=5/32\).

Consequently,

\[
\boxed{
\begin{aligned}
\rho_{\mathrm{CRI}}&=3.2,\\
\mathscr S^\star&=\{\{0\}\},\\
\operatorname{supp}(\widehat x)&=\{1,2\}.
\end{aligned}
}
\]

**Conclusion:** A value \(\rho_{\mathrm{CRI}}=3.2\) can accompany perfectly identifiable causal support.

The failure is then a convex relaxation failure, not an information-theoretic impossibility.

---

# 5.7 Explicit counterexample B — No unique finest superposition quotient

Take four scalar groups and

\[
c=\frac{16}{5}.
\]

Define the dictionary

\[
A=
\begin{pmatrix}
1&1&c&c\\
1&-1&0&0\\
0&0&c&-c
\end{pmatrix},
\]

and observation

\[
b=
\begin{pmatrix}2\\0\\0\end{pmatrix},
\qquad R=2.
\]

The two minimum-cardinality representations are

\[
x^{(12)}=(1,1,0,0),
\]

and

\[
x^{(34)}=
\left(0,0,\frac1c,\frac1c\right).
\]

No singleton can produce \(b\). A mixed pair containing one group from each pair cannot cancel both the second and third output coordinates.

Therefore,

\[
\boxed{
\mathscr S^\star=\{\{1,2\},\{3,4\}\}.
}
\tag{94}
\]

At the first representation, restricted dual stationarity gives

\[
\lambda_1=1,\qquad\lambda_2=0.
\]

The two off-support scores are

\[
c(1+\lambda_3),
\qquad c(1-\lambda_3).
\]

Their optimal maximum absolute value is \(c=3.2\).

The second representation has strictly smaller \(\ell_1\) objective,

\[
\frac2c=\frac58<2.
\]

Now consider the two quotient partitions

\[
\mathcal P_1=
\{\{1,3\},\{2,4\}\},
\]

and

\[
\mathcal P_2=
\{\{1,4\},\{2,3\}\}.
\]

Each block of either partition intersects both possible supports in (94). By Theorem 6F.1, both partitions are identifiable.

Neither refines the other.

Their common refinement is

\[
\{\{1\},\{2\},\{3\},\{4\}\},
\]

which is not identifiable.

Hence

\[
\boxed{
\text{There is no unique finest identifiable quotient partition.}
}
\]

This is a direct obstruction to any theorem claiming a universally unique minimal superposition clustering when CRI fails.

The exact object in the general case is the family (86), together with the existence test (89).

---

# 5.8 Explicit counterexample C — Pairwise block coherence is insufficient

This example is stronger: the two dictionaries have

- the same pairwise absolute normalized Gram matrix;
- the same number of groups;
- the same target;
- the same candidate \(S^\star\);
- the same optimal restricted CRI ratio \(3.2\);

yet only one has unique minimum-cardinality support.

Let \(e_1,\ldots,e_5\) be the standard basis of \(\mathbb R^5\), and define

\[
a_1=e_1+e_2,\qquad
a_2=e_1+e_3,
\]

\[
a_3^+=e_2+e_3,
\qquad
a_3^-=e_2-e_3.
\]

Also set

\[
a_4=e_4,
\qquad
a_5=\frac{16}{5}e_4+e_5,
\qquad
a_6=\frac{16}{5}e_4-e_5.
\]

Define

\[
A_+=[a_1,a_2,a_3^+,a_4,a_5,a_6],
\]

\[
A_-=[a_1,a_2,a_3^-,a_4,a_5,a_6].
\]

Use the common target

\[
b=a_1-2a_2+e_4
=
(-1,1,-2,1,0)^\top,
\]

unit scalar group weights, and \(R=10\).

The common candidate representation is

\[
x^\star=(1,-2,0,1,0,0),
\]

with support

\[
S^\star=\{1,2,4\}.
\]

## Identical pairwise normalized coherence

For both dictionaries, the first three columns have squared norm \(2\), and every distinct pair among those columns has inner-product magnitude \(1\).

Hence the pairwise normalized absolute inner products of the first three groups are all \(1/2\).

The final three columns are identical across both dictionaries and orthogonal to the first three columns.

Thus

\[
\boxed{
\left|
\operatorname{diag}(\|a_j^+\|^{-1})
A_+^\top A_+
\operatorname{diag}(\|a_j^+\|^{-1})
\right|
=
\left|
\operatorname{diag}(\|a_j^-\|^{-1})
A_-^\top A_-
\operatorname{diag}(\|a_j^-\|^{-1})
\right|.
}
\tag{95}
\]

The absolute value here is entrywise.

## Identical CRI ratio

Restricted stationarity requires

\[
a_1^\top\lambda=1,
\quad
a_2^\top\lambda=-1,
\quad
a_4^\top\lambda=1.
\]

The final two off-support scores necessarily have the form

\[
\frac{16}{5}+\lambda_5,
\qquad
\frac{16}{5}-\lambda_5.
\]

Their maximum absolute value is at least \(16/5\).

The choice

\[
\lambda=(0,1,-1,1,0)
\]

satisfies all active conditions. The third off-support score is respectively \(0\) or \(2\), while the other two equal \(16/5\).

Therefore,

\[
\boxed{
\rho_{\mathrm{CRI}}(A_+)
=
\rho_{\mathrm{CRI}}(A_-)
=
\frac{16}{5}.
}
\tag{96}
\]

## Different identifiability

The first three columns of \(A_+\) are linearly independent.

Therefore their representation of \(a_1-2a_2\) is unique, namely \((1,-2,0)\). The fourth group is the unique singleton generator for the \(e_4\) component.

Hence

\[
\boxed{
\mathscr S^\star(A_+,b)=\{\{1,2,4\}\}.
}
\]

For \(A_-\), however,

\[
a_3^-=a_1-a_2.
\]

Consequently,

\[
a_1-2a_2=-a_1+2a_3^-=a_3^--a_2.
\]

Each is a valid two-group representation of the initial three-coordinate component, and no singleton represents it.

Thus

\[
\boxed{
\mathscr S^\star(A_-,b)
=
\{\{1,2,4\},\{1,3,4\},\{2,3,4\}\}.
}
\]

The two systems have identical pairwise scalar-group coherence data and identical CRI ratio but different minimum-support identifiability.

Therefore:

\[
\boxed{
\text{No criterion based solely on pairwise absolute block coherences}
}
\]

\[
\boxed{
\text{and }\rho_{\mathrm{CRI}}\text{ can characterize general sparse identifiability.}
}
\]

Higher-order restricted block spaces or equivalent joint Gram information are necessary.

---

# 5.9 Consequence for your existing `cri_ratio = 3.2` fixture

The supplied fixture reports

\[
S^\star=\{0\},
\qquad
\operatorname{supp}_G(\widehat x)=\{0,1,2\}.
\]

For any quotient partition \(\mathcal P\), agreement between these two supports requires

\[
\pi_{\mathcal P}(\{0\})
=
\pi_{\mathcal P}(\{0,1,2\}).
\]

This is equivalent to

\[
\boxed{
[0]_{\mathcal P}=[1]_{\mathcal P}=[2]_{\mathcal P}.
}
\]

Thus the smallest cluster capable of reconciling the two reported supports must contain

\[
\boxed{B_{\mathrm{necessary}}=\{0,1,2\}.}
\]

If these are the only potentially active groups across the family being audited, then

\[
\boxed{
\mathcal P_{\mathrm{finest}}=\{\{0,1,2\}\}.
}
\]

There is a simple reason: every identifiable block must intersect the singleton support \(\{0\}\), and two disjoint blocks cannot both contain group \(0\).

More generally, whenever the family \(\mathscr A\) contains a singleton support, its only identifiable partition on \(U\) is the one-block partition \(\{U\}\).

**Honest scientific boundary:** This conclusion establishes the minimum quotient needed to reconcile the reported causal and SOCP supports. It does not establish that groups \(0,1,2\) are observationally indistinguishable. That latter claim requires the actual response dictionary, non-leakage constraints, and support-feasibility tests.

---

# 5.10 Python verification script

The following standalone script verifies the rational fixtures, the nonlinear coupling example, the strict-CRI boundary example, identical pairwise Gram magnitudes, support ambiguity, and failure of the unique-finest-partition property.

It uses NumPy and the standard library only.

```python
"""
M01 v2.1 mathematical frontier regression fixtures.

Requirements:
    Python >= 3.10
    NumPy >= 1.26

No cvxpy, neural weights, random search, or nonlinear optimizer.
The exact arguments are in the accompanying mathematical proofs.
"""

from itertools import combinations
import numpy as np

TOL = 1e-10
C = 16.0 / 5.0


def close(x, y, tol=TOL):
    return np.allclose(x, y, atol=tol, rtol=0.0)


def support_family(A, b, R):
    """All minimum-cardinality equality-feasible scalar supports.

    Returns one-based group labels.
    Uses the minimum-Euclidean-norm solution on each support.
    """
    A = np.asarray(A, dtype=float)
    b = np.asarray(b, dtype=float)
    n = A.shape[1]

    if np.linalg.norm(b) <= TOL:
        return {()}

    for k in range(1, n + 1):
        feasible = set()

        for S in combinations(range(n), k):
            AS = A[:, S]
            x = np.linalg.lstsq(AS, b, rcond=None)[0]

            if (
                np.linalg.norm(AS @ x - b) <= TOL
                and np.linalg.norm(x) <= R + TOL
            ):
                feasible.add(tuple(j + 1 for j in S))

        if feasible:
            return feasible

    return set()


def absolute_normalized_gram(A):
    A = np.asarray(A, dtype=float)
    col_norms = np.linalg.norm(A, axis=0)
    assert np.all(col_norms > 0.0)
    Q = A / col_norms
    return np.abs(Q.T @ Q)


def orth_basis(A, tol=TOL):
    """Orthonormal column-space basis."""
    A = np.asarray(A, dtype=float)
    if A.shape[1] == 0:
        return np.zeros((A.shape[0], 0))

    U, s, _ = np.linalg.svd(A, full_matrices=False)
    return U[:, s > tol]


def conditional_coherence(A, S, T):
    """Conditional support-space coherence; zero-based inputs."""
    A = np.asarray(A, dtype=float)
    S = set(S)
    T = set(T)
    I = S & T

    QI = orth_basis(A[:, sorted(I)])
    Pperp = np.eye(A.shape[0]) - QI @ QI.T

    QS = orth_basis(Pperp @ A[:, sorted(S)])
    QT = orth_basis(Pperp @ A[:, sorted(T)])

    if QS.shape[1] == 0 or QT.shape[1] == 0:
        return 0.0

    return float(np.linalg.svd(QS.T @ QT, compute_uv=False)[0])


def partitions(items):
    """Generate all set partitions exactly once."""
    items = tuple(items)

    if not items:
        yield ()
        return

    x = items[0]

    for P in partitions(items[1:]):
        yield (frozenset((x,)),) + P

        for j in range(len(P)):
            yield (
                P[:j]
                + (P[j] | frozenset((x,)),)
                + P[j + 1:]
            )


def quotient_support(P, S):
    S = set(S)
    return frozenset(B for B in P if B & S)


def identifiable(P, family):
    signatures = {quotient_support(P, S) for S in family}
    return len(signatures) == 1


def refines(P, Q):
    return all(any(B <= D for D in Q) for B in P)


def finest_identifiable(family):
    U = sorted(set().union(*(set(S) for S in family)))
    valid = [
        P for P in partitions(U)
        if identifiable(P, family)
    ]

    finest = [
        P for P in valid
        if all(refines(P, Q) for Q in valid)
    ]

    return valid, finest


# ------------------------------------------------------------
# 1. Boundary CRI = 1 with a unique optimizer
# ------------------------------------------------------------

def check_boundary_cri():
    # Variables (a,b,t), groups (a,b) and t.
    # a+t >= 1, b-t = 0.
    x = np.array([1.0, 0.0, 0.0])

    lam = 1.0
    nu = 0.0

    M = np.array([1.0, 0.0, 1.0])
    Cnl = np.array([0.0, 1.0, -1.0])

    z = lam * M - nu * Cnl

    assert close(z, [1.0, 0.0, 1.0])
    assert close(Cnl @ x, 0.0)

    rho = abs(z[2])
    assert close(rho, 1.0)

    # Equality on the exposed active-group ray forces b=0.
    # Non-leakage then forces t=0.
    # Active response then forces a=1.
    critical_matrix = np.array([
        [0.0, 1.0, 0.0],
        [0.0, 1.0, -1.0],
        [1.0, 0.0, 1.0],
    ])

    assert np.linalg.matrix_rank(critical_matrix) == 3

    print("Boundary CRI:", rho)
    print("Critical-face rank:", np.linalg.matrix_rank(critical_matrix))


# ------------------------------------------------------------
# 2. Coupled depth-3 nonlinear recovery fixture
# ------------------------------------------------------------

def check_depth3():
    R = 1.0 / 40.0
    w = np.array([2.0, 1.0, 3.0])

    x = np.array([1.0 / 50.0, 1.0 / 100.0, 0.0])
    b = np.array([151.0 / 5000.0, 1.0 / 50.0])

    def response(x):
        u, v, t = x
        return np.array([
            u + v + u * v,
            u + t + u * t,
        ])

    H1 = np.array([
        [0., 1., 0.],
        [1., 0., 0.],
        [0., 0., 0.],
    ])

    H2 = np.array([
        [0., 0., 1.],
        [0., 0., 0.],
        [1., 0., 0.],
    ])

    Jstar = np.array([
        [101.0 / 100.0, 51.0 / 50.0, 0.0],
        [1.0, 0.0, 51.0 / 50.0],
    ])

    lam = np.array([50.0 / 51.0, 103.0 / 102.0])
    z = Jstar.T @ lam

    assert close(response(x), b)
    assert np.linalg.norm(x) < R
    assert close(z[:2], w[:2])

    rho = abs(z[2]) / w[2]
    assert close(rho, 103.0 / 300.0)

    L = max(np.linalg.norm(H1, 2), np.linalg.norm(H2, 2))
    assert close(L, 1.0)

    gamma_lower = 0.1
    assert L * (R + np.linalg.norm(x)) < 2.0 * gamma_lower

    # Missing either u or v makes f1 <= R < b1.
    assert R < b[0]

    # Conservative coupled SOCP solution.
    vbar = b[0] - b[1]
    ubar = 1.0 - np.sqrt(1.0 - 2.0 * b[1] - vbar**2)
    xbar = np.array([ubar, vbar, 0.0])

    M = np.array([
        [1., 1., 0.],
        [1., 0., 1.],
    ])

    lower = M @ xbar - 0.5 * (xbar @ xbar)
    assert close(lower, b)
    assert np.linalg.norm(xbar) < R

    Lambda = 2.0 / (1.0 - ubar)
    lambda1 = 1.0 + Lambda * vbar
    lambda2 = Lambda - lambda1

    lam_bar = np.array([lambda1, lambda2])
    zbar = M.T @ lam_bar - Lambda * xbar

    assert np.all(lam_bar > 0.0)
    assert close(zbar[:2], w[:2])
    assert abs(zbar[2]) / w[2] < 1.0

    Q = Lambda * np.eye(3)
    assert np.linalg.eigvalsh(Q)[0] > 0.0

    print("Actual nonlinear CRI:", rho)
    print("Actual nonlinear edit:", x)
    print("Conservative SOCP edit:", xbar)
    print("Conservative SOCP CRI:", abs(zbar[2]) / w[2])


# ------------------------------------------------------------
# 3. CRI = 3.2, unique minimum support, failed l1 relaxation
# ------------------------------------------------------------

def check_unique_sparse_failure():
    A = np.array([
        [1.0, C, C],
        [0.0, 1.0, -1.0],
    ])

    b = np.array([1.0, 0.0])

    sparse = np.array([1.0, 0.0, 0.0])
    convex = np.array([0.0, 5.0 / 32.0, 5.0 / 32.0])

    assert close(A @ sparse, b)
    assert close(A @ convex, b)

    family = support_family(A, b, R=2.0)
    assert family == {(1,)}

    assert np.linalg.norm(convex, 1) < np.linalg.norm(sparse, 1)
    assert close(np.linalg.norm(convex, 1), 5.0 / 16.0)

    restricted_dual = np.array([1.0, 0.0])
    z = A.T @ restricted_dual

    assert close(z[0], 1.0)
    assert close(max(abs(z[1:])), 3.2)

    # Full dual certifies the l1 objective value 5/16.
    full_dual = np.array([5.0 / 16.0, 0.0])
    assert np.max(abs(A.T @ full_dual)) <= 1.0 + TOL
    assert close(b @ full_dual, np.linalg.norm(convex, 1))

    print("Unique minimum support:", family)
    print("Strict relaxation loss:", 1.0 - np.linalg.norm(convex, 1))


# ------------------------------------------------------------
# 4. Multiple incomparable minimal quotient partitions
# ------------------------------------------------------------

def check_no_finest_partition():
    A = np.array([
        [1.0, 1.0, C, C],
        [1.0, -1.0, 0.0, 0.0],
        [0.0, 0.0, C, -C],
    ])

    b = np.array([2.0, 0.0, 0.0])

    family = support_family(A, b, R=2.0)
    assert family == {(1, 2), (3, 4)}

    valid, finest = finest_identifiable(family)

    P1 = (
        frozenset((1, 3)),
        frozenset((2, 4)),
    )

    P2 = (
        frozenset((1, 4)),
        frozenset((2, 3)),
    )

    assert identifiable(P1, family)
    assert identifiable(P2, family)

    assert not refines(P1, P2)
    assert not refines(P2, P1)

    assert len(valid) == 3
    assert len(finest) == 0

    print("Ambiguous sparse supports:", family)
    print("Identifiable quotient count:", len(valid))
    print("Finest quotient count:", len(finest))


# ------------------------------------------------------------
# 5. Same pairwise normalized Gram and CRI, different ambiguity
# ------------------------------------------------------------

def dictionary(sign):
    return np.array([
        [1., 1., 0., 0., 0., 0.],
        [1., 0., 1., 0., 0., 0.],
        [0., 1., sign, 0., 0., 0.],
        [0., 0., 0., 1., C, C],
        [0., 0., 0., 0., 1., -1.],
    ])


def check_pairwise_insufficiency():
    Aplus = dictionary(+1.0)
    Aminus = dictionary(-1.0)

    b = np.array([-1., 1., -2., 1., 0.])

    xstar = np.array([1., -2., 0., 1., 0., 0.])
    lam = np.array([0., 1., -1., 1., 0.])

    assert close(Aplus @ xstar, b)
    assert close(Aminus @ xstar, b)

    Gplus = absolute_normalized_gram(Aplus)
    Gminus = absolute_normalized_gram(Aminus)

    assert close(Gplus, Gminus)

    active = [0, 1, 3]
    inactive = [2, 4, 5]

    for A in (Aplus, Aminus):
        z = A.T @ lam
        assert close(z[active], [1., -1., 1.])
        assert close(np.max(abs(z[inactive])), 3.2)

    Fplus = support_family(Aplus, b, 10.0)
    Fminus = support_family(Aminus, b, 10.0)

    assert Fplus == {(1, 2, 4)}
    assert Fminus == {
        (1, 2, 4),
        (1, 3, 4),
        (2, 3, 4),
    }

    # Compare S={1,2,4} against T={1,3,4}.
    # Their common groups {1,4} must be projected out.
    mu_plus = conditional_coherence(
        Aplus, (0, 1, 3), (0, 2, 3)
    )

    mu_minus = conditional_coherence(
        Aminus, (0, 1, 3), (0, 2, 3)
    )

    assert mu_plus < 1.0 - 1e-8
    assert close(mu_minus, 1.0)

    print("Absolute Gram delta:",
          np.max(abs(Gplus - Gminus)))
    print("A+ minimum supports:", Fplus)
    print("A- minimum supports:", Fminus)
    print("A+ conditional coherence:", mu_plus)
    print("A- conditional coherence:", mu_minus)


# ------------------------------------------------------------
# 6. Reconcile the reported original Track 6C support pair
# ------------------------------------------------------------

def check_original_support_pattern():
    family = {(0,), (0, 1, 2)}

    valid, finest = finest_identifiable(family)

    assert len(valid) == 1
    assert len(finest) == 1
    assert set(finest[0]) == {frozenset((0, 1, 2))}

    print("Original support-agreement quotient:", finest[0])


if __name__ == "__main__":
    check_boundary_cri()
    check_depth3()
    check_unique_sparse_failure()
    check_no_finest_partition()
    check_pairwise_insufficiency()
    check_original_support_pattern()

    print("All mathematical regression fixtures passed.")
```

The last success message is conditional on actual execution. The assertions above are supplied for reproducibility, not reported as executed tests.

Expected principal invariants include:

| Fixture | Expected invariant |
|---|---:|
| CRI boundary unique solution | \(\rho=1\), critical-face rank \(3\) |
| Depth-3 nonlinear fixture | \(\rho=103/300\) |
| Depth-3 coupled Hessian norm | \(1\) |
| Unique-sparse relaxation failure | \(\rho=16/5,\ P_{\mathrm{SOCP}}=5/16\) |
| No-finest-quotient fixture | 3 identifiable partitions, 0 finest partitions |
| Identical pairwise Gram fixture | Absolute normalized Gram difference \(0\) |
| \(A_+\) minimum support count | 1 |
| \(A_-\) minimum support count | 3 |
| Original support-agreement quotient | \(\{\{0,1,2\}\}\) |

---

# 6. Lean 4.36.0 theorem signatures

## 6.1 Formalization conventions

The following is a proposed signature module for integration into `M01V2Core.lean` or, preferably, a separate `M01V21Frontiers.lean`.

To keep the signature artifact free of admitted proofs and custom axioms, each statement is represented as a named Lean proposition of type `Prop`. The corresponding theorem declaration uses that proposition as its result type.

For example, the intended theorem is

```lean
theorem deterministic_conic_kink_collapse
    (T : Set Y) (H : Set (X → Y))
    (F₀ : Y) (J : X →L[ℝ] Y) (L R : ℝ) :
    KinkCollapseSig T H F₀ J L R
```

with its proof subsequently supplied in the implementation module.

This separation is intentional: **these are theorem signatures, not a claim that the new proofs have already been accepted by Lean's kernel.**

The signatures use the stronger Taylor-envelope formulation of Theorem 1C. This avoids prematurely coupling its topological proof to a particular implementation of \(C^{1,1}\), anisotropic whitening, or support-function extended reals.

---

## 6.2 Theorem 1C — Deterministic conic collapse signature

```lean
import Mathlib

open Set
open scoped InnerProductSpace

noncomputable section

namespace M01V2.Frontiers

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Supporting-normal upper cut for the lower saddle value.

    Quantifying over all finite supporting upper bounds c avoids
    extended-real support-function conventions. -/
def LowerSaddleCut
    (T : Set Y) (A : X → Y)
    (L R b : ℝ) : Prop :=
  ∀ n : Y, ‖n‖ = 1 →
    ∀ c : ℝ,
      (∀ t ∈ T, ⟪n, t⟫_ℝ ≤ c) →
      ∃ u : X, ‖u‖ ≤ R ∧
        ⟪n, A u⟫_ℝ - c + L * ‖u‖ ^ 2 / 2 ≤ b

/-- The continuous vector Taylor envelope. -/
def TaylorEnvelope
    (A F : X → Y) (L R : ℝ) : Prop :=
  ContinuousOn F (Metric.closedBall (0 : X) R) ∧
    ∀ u : X, ‖u‖ ≤ R →
      ‖F u - A u‖ ≤ L * ‖u‖ ^ 2 / 2

/-- Aligned quadratic adversary. -/
def AlignedQuadratic
    (A : X → Y) (L : ℝ) (n : Y) : X → Y :=
  fun u => A u + (L * ‖u‖ ^ 2 / 2) • n

/-- Theorem 1C: deterministic and convexified-output upper cuts
    are both exactly the normal lower-saddle upper cut. -/
def KinkCollapseSig
    (T : Set Y) (H : Set (X → Y))
    (F₀ : Y) (J : X →L[ℝ] Y)
    (L R : ℝ) : Prop :=
  let A : X → Y := fun u => F₀ + J u
  let B := Metric.closedBall (0 : X) R
  FiniteDimensional ℝ X →
  FiniteDimensional ℝ Y →
  0 ≤ L →
  0 ≤ R →
  T.Nonempty →
  IsClosed T →
  Convex ℝ T →
  (∀ F ∈ H, TaylorEnvelope A F L R) →
  (∀ n : Y, ‖n‖ = 1 →
    AlignedQuadratic A L n ∈ H) →
  ∀ b : ℝ, 0 ≤ b →
    ((∀ F ∈ H, ∃ u ∈ B,
        Metric.infDist (F u) T ≤ b) ↔
      LowerSaddleCut T A L R b) ∧
    ((∀ F ∈ H, ∃ y ∈ convexHull ℝ (F '' B),
        Metric.infDist y T ≤ b) ↔
      LowerSaddleCut T A L R b)
```

### Why the upper-cut formulation is exact

Two finite nonnegative minimax values are equal if and only if they have the same nonnegative upper cuts.

Thus the proposition `KinkCollapseSig` is an exact value-equality formulation, not merely a one-sided bound.

The randomized portion uses `convexHull ℝ (F '' B)`. In finite-dimensional output space, this is precisely the set of finite-mixture outputs; compactness and Carathéodory connect it to the probability-measure formulation.

---

## 6.3 Fixed-point helper signature for Theorem 1C

The key new helper should be isolated as its own reusable theorem.

```lean
/-- The regularized supporting-normal best-response property.

    The existence of this pair is the fixed-point step in
    the deterministic minimax proof. -/
def NormalBestResponseSig
    (T : Set Y) (F : X → Y)
    (J : X →L[ℝ] Y)
    (L R ε : ℝ) : Prop :=
  let B := Metric.closedBall (0 : X) R
  FiniteDimensional ℝ X →
  FiniteDimensional ℝ Y →
  0 ≤ L →
  0 ≤ R →
  0 < ε →
  T.Nonempty →
  IsClosed T →
  Convex ℝ T →
  ContinuousOn F B →
  (∀ u ∈ B, F u ∉ T) →
  ∃ u ∈ B, ∃ n : Y, ∃ p ∈ T,
    ‖n‖ = 1 ∧
    (∀ t ∈ T, ⟪n, t⟫_ℝ ≤ ⟪n, p⟫_ℝ) ∧
    Metric.infDist (F u) T =
      ⟪n, F u⟫_ℝ - ⟪n, p⟫_ℝ ∧
    ∀ v ∈ B,
      ⟪n, J u⟫_ℝ + (L + ε) * ‖u‖ ^ 2 / 2 ≤
      ⟪n, J v⟫_ℝ + (L + ε) * ‖v‖ ^ 2 / 2

/-- One-sided form of Theorem 1C, requiring no aligned
    quadratic membership assumption. -/
def DeterministicEnvelopeBoundSig
    (T : Set Y) (F : X → Y)
    (F₀ : Y) (J : X →L[ℝ] Y)
    (L R b : ℝ) : Prop :=
  let A : X → Y := fun u => F₀ + J u
  FiniteDimensional ℝ X →
  FiniteDimensional ℝ Y →
  0 ≤ L →
  0 ≤ R →
  0 ≤ b →
  T.Nonempty →
  IsClosed T →
  Convex ℝ T →
  TaylorEnvelope A F L R →
  LowerSaddleCut T A L R b →
  ∃ u : X, ‖u‖ ≤ R ∧
    Metric.infDist (F u) T ≤ b
```

This helper is the main new formalization dependency. Whether the pinned Mathlib release already exposes the required Brouwer statement directly must be checked against that release; otherwise a separate finite-dimensional fixed-point development is required.

---

## 6.4 Depth-3 exact Hessian and curvature signatures

```lean
variable {U V : Type*}
variable [NormedAddCommGroup U] [NormedSpace ℝ U]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Layerwise value, first-derivative and second-derivative
    bounds on a common edit ball.

    r h is the norm of the relevant layer component of h. -/
def LayerControl
    (W : X → U) (r : X → ℝ)
    (R c t η : ℝ) : Prop :=
  ContDiff ℝ 2 W ∧
  ∀ x : X, ‖x‖ ≤ R →
    ‖W x‖ ≤ c ∧
    ∀ h : X,
      ‖fderiv ℝ W x h‖ ≤ t * r h ∧
      ‖fderiv ℝ (fderiv ℝ W) x h h‖ ≤
        η * (r h) ^ 2

/-- Exact coupled product-rule Hessian. -/
def CoupledHessianSig
    (B : V →L[ℝ] U →L[ℝ] ℝ)
    (W₁ : X → U) (W₂ : X → V) : Prop :=
  let f : X → ℝ := fun x => B (W₂ x) (W₁ x)
  ContDiff ℝ 2 W₁ →
  ContDiff ℝ 2 W₂ →
  ∀ x h k : X,
    fderiv ℝ (fderiv ℝ f) x h k =
      B (fderiv ℝ (fderiv ℝ W₂) x h k) (W₁ x) +
      B (W₂ x) (fderiv ℝ (fderiv ℝ W₁) x h k) +
      B (fderiv ℝ W₂ x h) (fderiv ℝ W₁ x k) +
      B (fderiv ℝ W₂ x k) (fderiv ℝ W₁ x h)

/-- Integrated coupled curvature bound, retaining the cross term. -/
def CoupledTaylorSig
    (B : V →L[ℝ] U →L[ℝ] ℝ)
    (W₁ : X → U) (W₂ : X → V)
    (r₁ r₂ : X → ℝ)
    (R c₁ c₂ t₁ t₂ η₁ η₂ γ : ℝ) : Prop :=
  let f : X → ℝ := fun x => B (W₂ x) (W₁ x)
  0 ≤ R →
  0 ≤ γ →
  0 ≤ c₁ → 0 ≤ c₂ →
  0 ≤ t₁ → 0 ≤ t₂ →
  0 ≤ η₁ → 0 ≤ η₂ →
  (∀ h, 0 ≤ r₁ h) →
  (∀ h, 0 ≤ r₂ h) →
  (∀ v u, |B v u| ≤ γ * ‖v‖ * ‖u‖) →
  LayerControl W₁ r₁ R c₁ t₁ η₁ →
  LayerControl W₂ r₂ R c₂ t₂ η₂ →
  ∀ x y : X, ‖x‖ ≤ R → ‖y‖ ≤ R →
    let h := y - x
    |f y - f x - fderiv ℝ f x h| ≤
      γ / 2 *
        (c₂ * η₁ * (r₁ h) ^ 2 +
         2 * t₁ * t₂ * r₁ h * r₂ h +
         c₁ * η₂ * (r₂ h) ^ 2)

/-- Scalar spectral collapse of the two-layer curvature majorant. -/
def CoupledSpectralBoundSig
    (a b c s t : ℝ) : Prop :=
  0 ≤ a → 0 ≤ b → 0 ≤ c →
  a * s ^ 2 + 2 * b * s * t + c * t ^ 2 ≤
    ((a + c + Real.sqrt ((a - c) ^ 2 + 4 * b ^ 2)) / 2) *
      (s ^ 2 + t ^ 2)

/-- Anisotropic PSD majorant from Young's inequality. -/
def CoupledYoungBoundSig
    (a b c s t ω : ℝ) : Prop :=
  0 ≤ b →
  0 < ω →
  a * s ^ 2 + 2 * b * s * t + c * t ^ 2 ≤
    (a + ω * b) * s ^ 2 + (c + b / ω) * t ^ 2
```

The spectral result can be proved algebraically by showing the associated \(2\times2\) matrix difference is positive semidefinite. It does not require developing the full spectral theorem exclusively for this lemma.

---

## 6.5 Shared group-norm and KKT definitions

For formalization, use a group projection family

\[
p_j:X\to X
\]

with \(p_jx\) representing the corresponding block embedded in the ambient space.

A general product-space representation can be substituted later without changing the mathematical argument.

```lean
variable {G I : Type*}
variable [Fintype G] [Fintype I]

/-- Weighted group-l1/l2 objective. -/
def GroupCost
    (p : G → X →L[ℝ] X)
    (w : G → ℝ) (x : X) : ℝ :=
  ∑ j, w j * ‖p j x‖

/-- Group support. -/
def GroupSupport
    (p : G → X →L[ℝ] X) (x : X) : Set G :=
  {j | p j x ≠ 0}

/-- Feasibility in a linear non-leakage subspace. -/
def CausalFeasible
    (N : Submodule ℝ X)
    (f : I → X → ℝ)
    (b : I → ℝ) (R : ℝ) (x : X) : Prop :=
  x ∈ N ∧
  ‖x‖ ≤ R ∧
  ∀ i, b i ≤ f i x

/-- The blockwise subgradient exposes x at the given weights. -/
def GroupNorming
    (p : G → X →L[ℝ] X)
    (w : G → ℝ)
    (x : X) (z : G → X) : Prop :=
  ∀ j,
    ‖z j‖ ≤ w j ∧
    ⟪z j, p j x⟫_ℝ = w j * ‖p j x‖

/-- Strict off-support CRI. -/
def StrictGroupCRI
    (p : G → X →L[ℝ] X)
    (w : G → ℝ)
    (x : X) (z : G → X) : Prop :=
  ∀ j, p j x = 0 → ‖z j‖ < w j

/-- KKT stationarity restricted to the non-leakage subspace.

    The J_NLᵀ ν term is eliminated by testing only directions
    belonging to the non-leakage kernel N. -/
def RestrictedKKT
    (N : Submodule ℝ X)
    (p : G → X →L[ℝ] X)
    (w : G → ℝ)
    (f : I → X → ℝ)
    (b : I → ℝ) (R : ℝ)
    (x : X) (z : G → X)
    (a : I → ℝ) (τ : ℝ) : Prop :=
  (∀ j, 0 < w j) ∧
  CausalFeasible N f b R x ∧
  GroupNorming p w x z ∧
  (∀ i, 0 ≤ a i) ∧
  0 ≤ τ ∧
  (∀ i, a i * (f i x - b i) = 0) ∧
  τ * (R ^ 2 - ‖x‖ ^ 2) = 0 ∧
  ∀ h ∈ N,
    (∑ j, ⟪z j, p j h⟫_ℝ) =
      (∑ i, a i * fderiv ℝ (f i) x h) -
        τ * ⟪x, h⟫_ℝ
```

The abstract submodule \(N\) is instantiated with \(\mathcal N_{\mathrm{NL}}\) for the original Track 6 model.

---

## 6.6 Theorem 6D.1–6D.2 — Global SOCP optimality and exact exposed face

Here the scalar functions \(q_i(h)\) stand for

\[
q_i(h)=\langle h,H_i^-h\rangle.
\]

Using a scalar quadratic remainder makes the signature independent of a particular self-adjoint-operator API.

```lean
/-- Exact quadratic lower-response expansion. -/
def ConcaveQuadraticExpansion
    (f : I → X → ℝ)
    (q : I → X → ℝ)
    (x : X) : Prop :=
  ∀ i h,
    0 ≤ q i h ∧
    f i (x + h) =
      f i x + fderiv ℝ (f i) x h - q i h / 2

/-- The exact primal-dual objective-gap identity (49). -/
def CoupledGapIdentitySig
    (N : Submodule ℝ X)
    (p : G → X →L[ℝ] X)
    (w : G → ℝ)
    (f q : I → X → ℝ)
    (b : I → ℝ) (R : ℝ)
    (x : X) (z : G → X)
    (a : I → ℝ) (τ : ℝ) : Prop :=
  RestrictedKKT N p w f b R x z a τ →
  ConcaveQuadraticExpansion f q x →
  ∀ y, CausalFeasible N f b R y →
    GroupCost p w y - GroupCost p w x =
      (∑ j, (w j * ‖p j y‖ - ⟪z j, p j y⟫_ℝ)) +
      (∑ i, a i * (f i y - b i)) +
      τ / 2 * (R ^ 2 - ‖y‖ ^ 2) +
      (τ * ‖y - x‖ ^ 2 +
        (∑ i, a i * q i (y - x))) / 2

/-- Global SOCP optimality and exact critical-face criterion. -/
def CoupledOptimalFaceSig
    (N : Submodule ℝ X)
    (p : G → X →L[ℝ] X)
    (w : G → ℝ)
    (f q : I → X → ℝ)
    (b : I → ℝ) (R : ℝ)
    (x : X) (z : G → X)
    (a : I → ℝ) (τ : ℝ) : Prop :=
  RestrictedKKT N p w f b R x z a τ →
  ConcaveQuadraticExpansion f q x →
  ∀ y, CausalFeasible N f b R y →
    GroupCost p w x ≤ GroupCost p w y ∧
    (GroupCost p w y = GroupCost p w x ↔
      GroupNorming p w y z ∧
      (∀ i, a i * (f i y - b i) = 0) ∧
      τ * (R ^ 2 - ‖y‖ ^ 2) = 0 ∧
      τ * ‖y - x‖ ^ 2 +
        (∑ i, a i * q i (y - x)) = 0)

/-- Strict CRI excludes every inactive group at every optimum. -/
def CoupledSupportRecoverySig
    (N : Submodule ℝ X)
    (p : G → X →L[ℝ] X)
    (w : G → ℝ)
    (f q : I → X → ℝ)
    (b : I → ℝ) (R : ℝ)
    (x : X) (z : G → X)
    (a : I → ℝ) (τ : ℝ) : Prop :=
  RestrictedKKT N p w f b R x z a τ →
  ConcaveQuadraticExpansion f q x →
  StrictGroupCRI p w x z →
  ∀ y, CausalFeasible N f b R y →
    GroupCost p w y ≤ GroupCost p w x →
    GroupSupport p y ⊆ GroupSupport p x

/-- A sufficient strict-curvature uniqueness condition. -/
def CoupledUniqueRecoverySig
    (N : Submodule ℝ X)
    (p : G → X →L[ℝ] X)
    (w : G → ℝ)
    (f q : I → X → ℝ)
    (b : I → ℝ) (R : ℝ)
    (x : X) (z : G → X)
    (a : I → ℝ) (τ : ℝ) : Prop :=
  RestrictedKKT N p w f b R x z a τ →
  ConcaveQuadraticExpansion f q x →
  StrictGroupCRI p w x z →
  (∀ h ∈ N,
    (∀ j, p j x = 0 → p j h = 0) →
    τ * ‖h‖ ^ 2 + (∑ i, a i * q i h) = 0 →
    h = 0) →
  ∀ y, CausalFeasible N f b R y →
    GroupCost p w y ≤ GroupCost p w x →
    y = x
```

The face condition in `CoupledOptimalFaceSig` is exact. The last signature is the more convenient sufficient uniqueness corollary.

---

## 6.7 Theorem 6D.3 — Actual-support exclusion

```lean
/-- Optimistic upper-envelope exclusion for a competing support.

    V is the competing support subspace intersected with
    the non-leakage kernel. m is the projected linear score.
    κ is the restricted positive-curvature upper bound. -/
def ActualSupportExclusionSig
    (V₀ : Submodule ℝ X)
    (f : I → X → ℝ)
    (b θ : I → ℝ)
    (m : X) (R κ : ℝ) : Prop :=
  0 ≤ R →
  0 ≤ κ →
  (∀ i, 0 ≤ θ i) →
  (∀ x ∈ V₀, ‖x‖ ≤ R →
    (∑ i, θ i * f i x) ≤
      ⟪m, x⟫_ℝ + κ * ‖x‖ ^ 2 / 2) →
  R * ‖m‖ + κ * R ^ 2 / 2 < (∑ i, θ i * b i) →
  ¬ ∃ x, CausalFeasible V₀ f b R x
```

This formulation separates the rowwise Taylor majorant from the final Farkas-style contradiction, allowing reuse of the existing Track 6A–6B algebraic infrastructure.

---

## 6.8 Theorem 6D.4 — Direct nonlinear sharpness and separation

The directional-derivative condition is represented using all norming subgradients. For a convex weighted group norm, this is equivalent to requiring nonpositivity of the directional derivative.

```lean
/-- Normalized, non-leaking objective-descent direction. -/
def GroupDescentDirection
    (N : Submodule ℝ X)
    (p : G → X →L[ℝ] X)
    (w : G → ℝ)
    (x : X) (R : ℝ) (h : X) : Prop :=
  h ∈ N ∧
  ‖h‖ = 1 ∧
  (‖x‖ = R → ⟪x, h⟫_ℝ ≤ 0) ∧
  ∀ z : G → X,
    GroupNorming p w x z →
    (∑ j, ⟪z j, p j h⟫_ℝ) ≤ 0

/-- Every normalized descent direction loses at least γ
    in one positively weighted active constraint. -/
def ActiveDescentSharpness
    (N : Submodule ℝ X)
    (p : G → X →L[ℝ] X)
    (w : G → ℝ)
    (f : I → X → ℝ)
    (a : I → ℝ)
    (x : X) (R γ : ℝ) : Prop :=
  0 < γ ∧
  ∀ h,
    GroupDescentDirection N p w x R h →
    ∃ i, 0 < a i ∧
      fderiv ℝ (f i) x h ≤ -γ

/-- Strict CRI plus restricted active injectivity yields
    a strictly positive uniform sharpness constant. -/
def StrictCRISharpnessSig
    (N : Submodule ℝ X)
    (p : G → X →L[ℝ] X)
    (w : G → ℝ)
    (f : I → X → ℝ)
    (b : I → ℝ) (R : ℝ)
    (x : X) (z : G → X)
    (a : I → ℝ) (τ : ℝ) : Prop :=
  FiniteDimensional ℝ X →
  RestrictedKKT N p w f b R x z a τ →
  StrictGroupCRI p w x z →
  (∀ h ∈ N,
    (∀ j, p j x = 0 → p j h = 0) →
    (∀ i, 0 < a i →
      fderiv ℝ (f i) x h = 0) →
    h = 0) →
  ∃ γ : ℝ,
    ActiveDescentSharpness N p w f a x R γ

/-- Quantitative exclusion radius for nonlinear competitors. -/
def NonlinearSeparationSig
    (N : Submodule ℝ X)
    (p : G → X →L[ℝ] X)
    (w : G → ℝ)
    (f : I → X → ℝ)
    (b a : I → ℝ)
    (x : X) (R L γ : ℝ) : Prop :=
  0 ≤ L →
  CausalFeasible N f b R x →
  (∀ i, 0 < a i → f i x = b i) →
  ActiveDescentSharpness N p w f a x R γ →
  (∀ i, 0 < a i →
    ∀ y, CausalFeasible N f b R y →
      f i y ≤
        f i x + fderiv ℝ (f i) x (y - x) +
        L * ‖y - x‖ ^ 2 / 2) →
  ∀ y, CausalFeasible N f b R y →
    GroupCost p w y ≤ GroupCost p w x →
    y = x ∨ 2 * γ ≤ L * ‖y - x‖

/-- Global nonlinear uniqueness from sharpness versus curvature. -/
def NonlinearUniqueRecoverySig
    (N : Submodule ℝ X)
    (p : G → X →L[ℝ] X)
    (w : G → ℝ)
    (f : I → X → ℝ)
    (b a : I → ℝ)
    (x : X) (R L γ : ℝ) : Prop :=
  0 ≤ L →
  CausalFeasible N f b R x →
  (∀ i, 0 < a i → f i x = b i) →
  ActiveDescentSharpness N p w f a x R γ →
  (∀ i, 0 < a i →
    ∀ y, CausalFeasible N f b R y →
      f i y ≤
        f i x + fderiv ℝ (f i) x (y - x) +
        L * ‖y - x‖ ^ 2 / 2) →
  L * (R + ‖x‖) < 2 * γ →
  ∀ y, CausalFeasible N f b R y →
    GroupCost p w y ≤ GroupCost p w x →
    y = x
```

The separation lemma should be proved before the uniqueness lemma. The latter then needs only the triangle inequality and the scalar contradiction

\[
2\gamma\le L\|y-x\|
\le L(R+\|x\|)<2\gamma.
\]

---

## 6.9 Theorem 6E — Joint block-coherence signatures

For the structural theorem, represent each support by its restricted response space

```lean
Finset G → Submodule ℝ Y
```

and require monotonicity under support enlargement.

```lean
variable [DecidableEq G]

/-- y has a minimum-cardinality realization on S. -/
def MinimumSupportAt
    (U₀ : Finset G → Submodule ℝ Y)
    (y : Y) (S : Finset G) : Prop :=
  y ∈ U₀ S ∧
  ∀ D : Finset G,
    D.card < S.card → y ∉ U₀ D

/-- Unit conditional block coherence, expressed as the
    existence of a common residual unit vector. -/
def ConditionalCoherenceOne
    (A B C : Submodule ℝ Y) : Prop :=
  ∃ y : Y,
    y ∈ A ∧
    y ∈ B ∧
    ‖y‖ = 1 ∧
    ∀ v ∈ C, ⟪v, y⟫_ℝ = 0

/-- Lemma 6E.1: residual coherence one iff the two response
    spaces have an extra intersection beyond their common space. -/
def ConditionalCoherenceSig
    (A B C : Submodule ℝ Y) : Prop :=
  FiniteDimensional ℝ Y →
  C ≤ A →
  C ≤ B →
  (ConditionalCoherenceOne A B C ↔
    ¬ A ⊓ B ≤ C)

/-- Theorem 6E.2: exact competing minimum-support criterion. -/
def JointBlockCoherenceSig
    (U₀ : Finset G → Submodule ℝ Y)
    (S T : Finset G) : Prop :=
  Finite G →
  FiniteDimensional ℝ Y →
  Monotone U₀ →
  S ≠ T →
  S.card = T.card →
  ((∃ y : Y,
      y ≠ 0 ∧
      MinimumSupportAt U₀ y S ∧
      MinimumSupportAt U₀ y T) ↔
    (ConditionalCoherenceOne
        (U₀ S) (U₀ T) (U₀ (S ∩ T)) ∧
      ∀ D : Finset G,
        D.card < S.card →
        D ≠ S ∩ T →
        ¬ U₀ S ⊓ U₀ T ≤ U₀ D))
```

The formulation `ConditionalCoherenceOne` avoids committing the first formalization pass to a particular operator-norm and orthogonal-projection API.

It is exactly equivalent to conditional principal-angle coherence one in finite-dimensional Euclidean spaces.

---

## 6.10 Finite-radius support collision signature

In Lean, avoid extended-real arithmetic for \(n_S(b)=+\infty\) by explicitly guarding every minimum-norm comparison with membership in \(U_S\).

```lean
/-- Minimum-cardinality support at a finite edit radius.
    n S y is relevant only when y belongs to U₀ S. -/
def MinimumSupportAtRadius
    (U₀ : Finset G → Submodule ℝ Y)
    (n : Finset G → Y → ℝ)
    (R : ℝ) (y : Y) (S : Finset G) : Prop :=
  y ∈ U₀ S ∧
  n S y ≤ R ∧
  ∀ D : Finset G,
    D.card < S.card →
    y ∈ U₀ D →
    R < n D y

/-- Theorem 6E.3 without division or extended-real infinities. -/
def BudgetedSupportCollisionSig
    (U₀ : Finset G → Submodule ℝ Y)
    (n : Finset G → Y → ℝ)
    (S T : Finset G) (R : ℝ) : Prop :=
  0 < R →
  S.card = T.card →
  (∀ D y, y ∈ U₀ D → y ≠ 0 → 0 < n D y) →
  (∀ D y, y ∈ U₀ D →
    ∀ c : ℝ, 0 < c →
      n D (c • y) = c * n D y) →
  ((∃ y : Y,
      y ≠ 0 ∧
      MinimumSupportAtRadius U₀ n R y S ∧
      MinimumSupportAtRadius U₀ n R y T) ↔
    ∃ y : Y,
      y ≠ 0 ∧
      y ∈ U₀ S ∧
      y ∈ U₀ T ∧
      ∀ D : Finset G,
        D.card < S.card →
        y ∈ U₀ D →
        max (n S y) (n T y) < n D y)
```

This is the existential, cross-multiplied version of \(\mathfrak A_R(S,T)>1\).

---

## 6.11 Exact conditional nonlinear support oracle signature

```lean
/-- Exact conditional support feasibility.

    D and Z are orthogonal parameter subspaces.
    The response is affine in the Z component for fixed d.
    a i d is the Riesz representative of row i on Z. -/
def ConditionalSupportOracleSig
    (D Z : Submodule ℝ X)
    (f : I → X → ℝ)
    (a : I → X → X)
    (b : I → ℝ) (R : ℝ) : Prop :=
  FiniteDimensional ℝ X →
  Nonempty I →
  0 ≤ R →
  (∀ d ∈ D, ∀ z ∈ Z, ⟪d, z⟫_ℝ = 0) →
  (∀ i, ∀ d ∈ D,
    a i d ∈ Z ∧
    ∀ z ∈ Z, ‖d + z‖ ≤ R →
      f i (d + z) = f i d + ⟪a i d, z⟫_ℝ) →
  ((∃ x, CausalFeasible (D ⊔ Z) f b R x) ↔
    ∃ d ∈ D, ‖d‖ ≤ R ∧
      ∀ θ : I → ℝ,
        (∀ i, 0 ≤ θ i) →
        (∑ i, θ i) = 1 →
        0 ≤
          (∑ i, θ i * (f i d - b i)) +
          Real.sqrt (R ^ 2 - ‖d‖ ^ 2) *
            ‖∑ i, θ i • a i d‖)
```

This signature uses

\[
\left\|\sum_i\theta_i a_i(d)\right\|
\]

instead of explicitly constructing the Gram matrix, because

\[
\left\|\sum_i\theta_i a_i(d)\right\|^2
=
\theta^\top G_T(d)\theta.
\]

The existential quantification over \(d\) is deliberate. It preserves the correct order of quantifiers and does not assume convexity of the complementary parameter optimization.

---

## 6.12 Theorem 6F — Exact quotient-cluster signatures

The following definitions operate directly on finite-family support abstractions. They do not require an inner-product or optimization library.

```lean
/-- A set of groups hits every possible support. -/
def HitsEvery
    (A : Set (Set G)) (B : Set G) : Prop :=
  ∀ S ∈ A, (B ∩ S).Nonempty

/-- A partition of a specified active group universe. -/
def GroupPartition
    (U₀ : Set G) (P : Set (Set G)) : Prop :=
  Set.sUnion P = U₀ ∧
  (∀ B ∈ P, B.Nonempty) ∧
  ∀ B ∈ P, ∀ D ∈ P,
    (B ∩ D).Nonempty → B = D

/-- Quotient support indicators are invariant across A. -/
def QuotientIdentifiable
    (A P : Set (Set G)) : Prop :=
  ∀ S ∈ A, ∀ T ∈ A, ∀ B ∈ P,
    ((B ∩ S).Nonempty ↔ (B ∩ T).Nonempty)

/-- Identifiable partition of the potentially active universe. -/
def GoodQuotient
    (A P : Set (Set G)) : Prop :=
  GroupPartition (Set.sUnion A) P ∧
  QuotientIdentifiable A P

/-- Every block of P is contained in a block of Q. -/
def PartitionRefines
    (P Q : Set (Set G)) : Prop :=
  ∀ B ∈ P, ∃ D ∈ Q, B ⊆ D

/-- Theorem 6F.1: exact hitting-set characterization. -/
def QuotientHittingSig
    (A P : Set (Set G)) : Prop :=
  GroupPartition (Set.sUnion A) P →
  (QuotientIdentifiable A P ↔
    ∀ B ∈ P, HitsEvery A B)

/-- Theorem 6F.2: exact admissibility of a candidate cluster. -/
def CandidateClusterSig
    (A : Set (Set G)) (B : Set G) : Prop :=
  let U₀ := Set.sUnion A
  B.Nonempty →
  B ⊆ U₀ →
  ((∃ P, GoodQuotient A P ∧ B ∈ P) ↔
    HitsEvery A B ∧
      (B = U₀ ∨ HitsEvery A (U₀ \ B)))

/-- A pair is inseparable by every identifiable bipartition. -/
def ForcedTogether
    (A : Set (Set G)) (j k : G) : Prop :=
  ∀ B : Set G,
    B ⊆ Set.sUnion A →
    HitsEvery A B →
    HitsEvery A (Set.sUnion A \ B) →
    (j ∈ B ↔ k ∈ B)

/-- Canonical forced-equivalence class. -/
def ForcedCluster
    (A : Set (Set G)) (j : G) : Set G :=
  {k | k ∈ Set.sUnion A ∧ ForcedTogether A j k}

/-- ForcedTogether is an equivalence relation. -/
def ForcedTogetherEquivalenceSig
    (A : Set (Set G)) : Prop :=
  Equivalence (ForcedTogether A)

/-- Theorem 6F.3: exact existence criterion for a finest
    identifiable quotient partition. -/
def FinestQuotientSig
    (A : Set (Set G)) : Prop :=
  A.Nonempty →
  (∀ S ∈ A, S.Nonempty) →
  ((∃ P : Set (Set G),
      GoodQuotient A P ∧
      ∀ Q : Set (Set G),
        GoodQuotient A Q →
        PartitionRefines P Q) ↔
    ∀ j ∈ Set.sUnion A,
      HitsEvery A (ForcedCluster A j))

/-- Singleton ambiguity anchor: agreeing with a singleton
    support forces all potentially active groups together. -/
def SingletonAnchorSig
    (A P : Set (Set G)) (j : G) : Prop :=
  ({j} : Set G) ∈ A →
  GoodQuotient A P →
  P = {Set.sUnion A}

end M01V2.Frontiers

end
```

The `SingletonAnchorSig` result directly captures the structural conclusion for the reported \(\{0\}\) versus \(\{0,1,2\}\) support pattern.

---

## 6.13 Recommended formalization dependency graph

The following is the suggested order for a Lean implementation.

```text
Track 1C
────────
projection_support_normal
        │
        ├── unit_normal_continuous_off_target
        │
        └── regularized_ball_best_response
                        │
           finite_dimensional_ball_fixed_point
                        │
                        ▼
              normal_best_response
                        │
                        ▼
         deterministic_envelope_bound
                        │
            aligned_quadratic_lower
                        │
                        ▼
          deterministic_conic_kink_collapse


Track 6D
────────
bilinear_lora_hessian_bound          [existing Track 4B]
                │
                ▼
       coupled_product_hessian
                │
        coupled_spectral_bound
                │
        coupled_young_bound
                │
                ▼
       coupled_taylor_envelope
                │
       ┌────────┴─────────┐
       ▼                  ▼
coupled_gap_identity   actual_support_exclusion
       │
       ▼
coupled_optimal_face
       │
       ├── strict_cri_support_recovery
       └── coupled_unique_recovery

restricted_kkt
       │
       ▼
strict_cri_implies_sharpness
       │
       ▼
nonlinear_competitor_separation
       │
       ▼
nonlinear_unique_recovery


Track 6E–6F
───────────
conditional_coherence_one
       │
finite_union_proper_subspaces
       │
       ▼
joint_block_coherence_collision
       │
       └── budgeted_support_collision

conditional_affine_response
       │
compact_convex_orthant_separation
       │
       ▼
conditional_support_oracle
       │
       ▼
minimum_support_family
       │
       ▼
quotient_hitting_characterization
       │
       ├── candidate_cluster_characterization
       ├── forced_together_equivalence
       ├── singleton_anchor_collapse
       └── finest_quotient_iff
```

The algebraic gap identity and quotient combinatorics are good first implementation targets. The finite-dimensional fixed-point bridge, the \(C^2\) Taylor-integral bridge, and the convex-separation bridge are the more substantial analysis dependencies.

---

# 7. Proposed M01 v2.1 acceptance-matrix amendments

| Gate | Proposed theorem | Classification | Exact acceptance claim |
|---|---|---|---|
| **G1-C** | Deterministic Taylor-envelope minimax collapse | `PROVED_EXACT` mathematically | \(v_{*,\mathrm{det}}^{\mathcal K}=v_{*,\mathrm{rand}}^{\mathcal K}=v_{*,\mathrm{low}}^{\mathcal K}\) |
| **G1-C-Edge** | Deterministic collapse under rank deficiency, \(R=0\), \(L_{\mathrm{lip}}=0\) | `PROVED_EXACT` mathematically | No rank assumption; \(\varepsilon\downarrow0\) regularization handles flat best responses |
| **G6-D-Hess** | Coupled two-layer ReLU-LoRA Hessian | `PROVED_EXACT` mathematically | Four-term Hessian (28), curvature matrix (30), scalar modulus (31) |
| **G6-D-SOCP** | Curvature-corrected coupled SOCP | `CERTIFIED_INNER` | Every conservative feasible point is feasible for the actual fixed-gate network |
| **G6-D-CRI** | Coupled CRI and exact exposed-face characterization | `PROVED_EXACT` mathematically | Global objective-gap identity (49); all optimizers characterized by (51) |
| **G6-D-True** | Direct nonconvex localization | `PROVED_EXACT` sufficient certificate | \(L_{\max,+}(R+\|x^\star\|)<2\Gamma\) implies unique true-network optimum |
| **G6-D-Min** | Actual competing-support exclusion | `PROVED_EXACT` implication | Optimistic curvature exclusion (54) rules out actual nonlinear supports |
| **G6-E-Linear** | Exact restricted joint block coherence | `PROVED_EXACT` mathematically | Competing minimum supports iff (68) |
| **G6-E-Budget** | Exact finite-radius collision criterion | `PROVED_EXACT` mathematically | Competing supports for some observation iff \(\mathfrak A_R(S,T)>1\) |
| **G6-E-Nonlinear** | Conditional affine Depth-3 support oracle | `PROVED_EXACT` mathematically | Actual support feasibility iff \(\eta_T^{(3)}\ge0\) |
| **G6-F-Quotient** | Exact minimal identifiable cluster theorem | `PROVED_EXACT` mathematically | Candidate-cluster characterization (85)–(86) |
| **G6-F-Finest** | Existence of a unique finest quotient | `PROVED_EXACT` mathematically | Finest partition exists iff every forced-equivalence class hits every possible support |
| **G6-F-Obstruction** | Pairwise coherence and strict-CRI converse failures | `EXPLICIT_COUNTEREXAMPLE` | Rational fixtures in §§2.1 and 5.6–5.8 |
| **G5-v2.1** | New Lean theorem signatures | `SIGNATURES_ONLY` | Requires implementation, actual compilation and `#print axioms` audit |

---

# 8. Final scientific assessment

## Frontier A is closed

The exact conclusion is

\[
\boxed{
\forall F\in\mathcal H_{W,\widehat D},
\qquad
\inf_{\|u\|_2\le R}
\operatorname{dist}_2(F(u),T_{\mathcal K})
\le
v_{*,\mathrm{low}}^{\mathcal K}.
}
\]

The aligned quadratics attain the converse worst-case guarantee.

The `t=9` kink discrepancy is therefore a loss of the scalar upper relaxation, not a fundamental deterministic-versus-randomized minimax obstruction.

This result is stronger than the original mission because its upper bound does not require differentiability beyond what is needed to establish the Taylor envelope.

## Frontier B(i) is closed as a certified recovery theorem

A rigorous Depth-3 extension requires three distinct ingredients:

\[
\boxed{
\text{Within-layer LoRA curvature}
+
\text{cross-layer coupling}
+
\text{restricted causal geometry}.
}
\]

The principal new recovery quantities are

\[
\boxed{
L_i^{(3)}
=
\frac{\gamma_i}{2}
\left[
c_2\eta_1+c_1\eta_2+
\sqrt{(c_2\eta_1-c_1\eta_2)^2+4t_1^2t_2^2}
\right],
}
\]

\[
\boxed{
z=M^\top\lambda-C^\top\nu-
\left(\tau I+\sum_i\lambda_iH_i^-\right)x^\star,
}
\]

and, for the actual nonlinear problem,

\[
\boxed{
L_{\max,+}(R+\|x^\star\|_2)<2\Gamma.
}
\]

The conservative SOCP and actual nonlinear recovery claims have been kept logically separate.

## Frontier B(ii) has an exact characterization, with a genuine impossibility boundary

There is no universally valid scalar-coherence or CRI-only formula for the minimal identifiable superposition cluster.

The exact replacement is:

\[
\boxed{
\begin{array}{c}
\text{Restricted joint block geometry}\\
\text{or exact nonlinear support oracle}
\end{array}
\Longrightarrow
\mathscr S^\star
\Longrightarrow
\text{identifiable quotient partitions}.
}
\]

The central partial-identifiability criterion is

\[
\boxed{
\mathcal P\text{ identifiable}
\iff
\forall B\in\mathcal P,\;\forall S\in\mathscr S^\star,
\quad B\cap S\ne\varnothing.
}
\]

A unique finest quotient exists exactly under (89). Without that condition, multiple incomparable minimal clusterings are mathematically unavoidable.

### Remaining genuine open frontier

The outstanding question after these results is primarily **computational**, not the existence of a mathematical characterization:

> Can the exact restricted-support and quotient-identifiability criteria be evaluated efficiently for large neuron-group dictionaries and multilayer LoRA parameterizations, without enumerating exponentially many supports, activation masks, or competing quotient partitions?

The results above do not establish such an efficient algorithm. They instead provide exact acceptance criteria against which future tractable relaxations, screening methods, or branch-and-bound certificates can be audited.

That is the appropriate honest boundary for an M01 v2.1 mathematical release.
