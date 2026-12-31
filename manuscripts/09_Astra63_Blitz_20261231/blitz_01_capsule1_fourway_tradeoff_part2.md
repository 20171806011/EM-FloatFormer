# Continuation: 01_capsule1_fourway_tradeoff

> **Model**: `gpt-6.3-astra` | **Effort**: `medium` | **Prev**: `resp_047e67fb550efa8c006b365a29777c87d292970aa668c78548` | **Resp**: `resp_047e67fb550efa8c006b366108945c87d2990f43952eb9d492` | **Status**: `completed` | **Elapsed**: `791.66s` | **Usage**: `{"input_tokens": 52769, "input_tokens_details": {"cache_write_tokens": 0, "cache_write_tokens_details": {"ttl_12h_tokens": 0, "ttl_30m_tokens": 0}, "cached_tokens": 52766}, "output_tokens": 41415, "output_tokens_details": {"reasoning_tokens": 137}, "total_tokens": 94184}`

---

ally to the squared scaling coefficients:
\[
b_{\mathrm{tgt},e}-F_{g,e}(u)=\frac{d\,t_e^2}{s_r^2},
\qquad e\in A_r,
\]
and
\[
-\tau_{\mathrm{reg}}-F_{g,e}(u)
=\frac{d\,(t_e^{\mathrm p})^2}{s_r^2},
\qquad e\in P_r.
\]

These choices attain equality in (18).

Under hard safety, set the protected coordinates exactly at their allowed lower boundary and distribute the remaining deficit among objective coordinates according to
\[
b_{\mathrm{tgt},e}-F_{g,e}(u)
=\frac{d\,t_e^2}{(s_r^{\mathrm{hard}})^2}.
\]

This attains equality in (20).

If \(d\le0\), a mixed orbit can attain zero loss by meeting all objectives exactly and allocating the surplus to the protected coordinates.

Thus the capsule's proposed denominators, which use sums of scaling coefficients rather than Euclidean norms, are **valid but unnecessarily weak**.

Indeed,
\[
s_r
\le
\sum_{e\in A_r}t_e+\sum_{e\in P_r}t_e^{\mathrm p}.
\]

There are consequently three successive improvements:

1. Replace the \(\ell_1\) denominator by the \(\ell_2\) denominator.
2. Under hard safety, remove the protected scaling coefficients from the mixed-orbit denominator.
3. Aggregate disjoint orbit obstructions in quadrature rather than by their maximum.

---

## 5. Unified orbit functional

In the hard-safety setting, retain the purely objective and mixed orbits having at least one objective coordinate. Define
\[
\sigma_r=
\begin{cases}
s_r,&P_r=\varnothing,\\
s_r^{\mathrm{hard}},&P_r\ne\varnothing.
\end{cases}
\]

In the soft setting, instead take \(\sigma_r=s_r\).

Let \(P_{\mathrm{orb}}\) be the matrix whose \(r\)-th row is
\[
(P_{\mathrm{orb}})_{r,\cdot}
=\frac{\mathbf1_{O_r}^{\mathsf T}}{\sigma_r}.
\]

Define
\[
C_r=\frac{c_r}{\sigma_r},
\qquad
H_r(g,u)=\frac{h_r(g,u)}{\sigma_r}.
\]

Thus
\[
H(g,u)=P_{\mathrm{orb}}(F_g(u)-F(0)).
\]

Introduce the dual set
\[
\mathcal L=
\left\{
\lambda:
\|\lambda\|_2\le1,\quad
\lambda_r\ge0\ \text{on mixed orbits}
\right\}.
\]

Coordinates corresponding to purely objective orbits are unrestricted in sign.

Define
\[
\Phi(x):=\sup_{\lambda\in\mathcal L}\lambda^{\mathsf T}x.
\]

Explicitly,
\[
\Phi(x)^2
=
\sum_{r:\mathrm{pure}}x_r^2+
\sum_{r:\mathrm{mixed}}[x_r]_+^2.
\tag{23}
\]

Theorem 3 is equivalently
\[
\boxed{
\ell_{F_g}^{\mathcal K}(u;b_{\mathrm{tgt}})
\ge \Phi(C-H(g,u)).
}
\tag{24}
\]

Define the strengthened joint obstruction
\[
\boxed{
\Delta_{\mathrm{orb},2}^{\mathrm{joint}}
:=\Phi(C).
}
\tag{25}
\]

It satisfies
\[
\Delta_{\mathrm{orb},2}^{\mathrm{joint}}
\ge \Delta_{\mathrm{orb}}^{\mathrm{joint}}.
\tag{26}
\]

Under the Haar-neutrality assumption (11),
\[
\int H(g,u)\,d\mu_G(g)=0
\qquad\text{for every fixed }u.
\tag{27}
\]

Equation (27) is the exact centering condition needed for the information-to-geometry step.

---

# Part III. PROVED_EXACT — Corrected Target Lemma 1.1

## 6. General information–geometry transfer

Let
\[
\mathscr H:=\mathscr H_{k_{\mathrm{read}}},
\qquad U:=\pi(\mathscr H).
\]

The random edit is denoted by \(U\) in this proof to distinguish it from an arbitrary fixed edit \(u\).

For \(\lambda\in\mathcal L\), define
\[
f_\lambda(g,u):=\lambda^{\mathsf T}H(g,u)
\]
and its uniform amplitude
\[
A_\lambda:=
\sup_{\substack{g\in G_{\mathrm{sym}}\\u\in U_{\mathrm{act}}}}
|f_\lambda(g,u)|.
\tag{28}
\]

Also define
\[
A:=\sup_{\lambda\in\mathcal L}A_\lambda.
\]

We assume these amplitudes are finite.

The nuisance prior is Haar, the conditional information budget obeys
\[
I(g;\mathscr H)\le\mathcal B,
\]
and Haar neutrality holds.

### Theorem 4 — Exponential-moment transfer inequality

For every \(\lambda\in\mathcal L\) and every \(\beta>0\),
\[
\boxed{
\begin{aligned}
\mathbb E\ell_{F_g}^{\mathcal K}(U;b_{\mathrm{tgt}})
\ge{}&
\lambda^{\mathsf T}C\\
&-
\frac{
\mathcal B+
\ln\displaystyle\sup_{u\in U_{\mathrm{act}}}
\int e^{\beta f_\lambda(g,u)}\,d\mu_G(g)
}{\beta}.
\end{aligned}
}
\tag{29}
\]

Consequently,
\[
\boxed{
\mathbb E\ell_{F_g}^{\mathcal K}(U;b_{\mathrm{tgt}})
\ge
\sup_{\lambda\in\mathcal L}
\left\{
\lambda^{\mathsf T}C-
\inf_{\beta>0}
\frac{\mathcal B+\ln M_\lambda(\beta)}{\beta}
\right\},
}
\tag{30}
\]
where
\[
M_\lambda(\beta):=
\sup_{u\in U_{\mathrm{act}}}
\int e^{\beta f_\lambda(g,u)}\,d\mu_G(g).
\]

### Proof

Let
\[
P=P_{g,U},
\qquad
Q=\mu_G\otimes P_U.
\]

Because \(U\) is obtained from \(\mathscr H\),
\[
D_{\mathrm{KL}}(P\|Q)=I(g;U)
\le I(g;\mathscr H)\le\mathcal B.
\tag{31}
\]

For a bounded measurable function \(f\), define the exponentially tilted law
\[
\frac{dQ_\beta}{dQ}
=
\frac{e^{\beta f}}{\mathbb E_Qe^{\beta f}}.
\]

Nonnegativity of relative entropy yields
\[
\begin{aligned}
0
&\le D_{\mathrm{KL}}(P\|Q_\beta)\\
&=D_{\mathrm{KL}}(P\|Q)
-\beta\mathbb E_Pf
+\ln\mathbb E_Qe^{\beta f}.
\end{aligned}
\]

Therefore,
\[
\mathbb E_Pf
\le
\frac{D_{\mathrm{KL}}(P\|Q)+\ln\mathbb E_Qe^{\beta f}}{\beta}.
\]

Apply this with \(f=f_\lambda\). Since under \(Q\) the group element and the edit are independent,
\[
\mathbb E_Q e^{\beta f_\lambda}
\le
\sup_u\int e^{\beta f_\lambda(g,u)}\,d\mu_G(g).
\]

On the other hand, (24) implies
\[
\ell_{F_g}^{\mathcal K}(U;b_{\mathrm{tgt}})
\ge
\lambda^{\mathsf T}C-f_\lambda(g,U).
\]

Taking expectations and combining the preceding estimates proves (29). Optimizing over \(\beta\) and \(\lambda\) proves (30). \(\square\)

The advantage of (30) is that it preserves the actual response geometry. Pinsker is only one possible relaxation of this inequality.

---

## 7. Exact amplitude constants from the \(C^{1,1}\) model

Let
\[
J_g(0)=DF_g(0).
\]

Assume that \(L_{\mathrm{lip}}\) is measured in the unwhitened output Euclidean norm and the \(W\)-weighted edit norm:
\[
\|DF_g(u)-DF_g(v)\|_{W\to2}
\le
L_{\mathrm{lip}}\|u-v\|_W.
\tag{32}
\]

Then
\[
F_g(u)-F(0)=J_g(0)u+\mathcal R_g(u),
\]
where
\[
\|\mathcal R_g(u)\|_2
\le\frac{L_{\mathrm{lip}}}{2}\|u\|_W^2.
\tag{33}
\]

Indeed,
\[
\mathcal R_g(u)
=
\int_0^1(DF_g(tu)-DF_g(0))u\,dt,
\]
and applying (32) gives (33).

Consequently,
\[
\boxed{
\begin{aligned}
A_\lambda\le{}&
R_{\mathrm{ball}}
\sup_g
\|J_g(0)^{\mathsf T}P_{\mathrm{orb}}^{\mathsf T}\lambda\|_{W^{-1}}\\
&+
\frac{L_{\mathrm{lip}}R_{\mathrm{ball}}^2}{2}
\|P_{\mathrm{orb}}^{\mathsf T}\lambda\|_2.
\end{aligned}
}
\tag{34}
\]

A convenient uniform version is
\[
\boxed{
A\le
R_{\mathrm{ball}}
\sup_g\|P_{\mathrm{orb}}J_g(0)\|_{W\to2}
+
\frac{L_{\mathrm{lip}}R_{\mathrm{ball}}^2}{2}
\|P_{\mathrm{orb}}\|_{2\to2}.
}
\tag{35}
\]

Because the orbit rows have disjoint supports,
\[
\|P_{\mathrm{orb}}\|_{2\to2}
=
\max_r\frac{\sqrt{|O_r|}}{\sigma_r}.
\tag{36}
\]

If the smoothness condition is instead imposed on the whitened map,
\[
\|\widehat D^{-1}(DF_g(u)-DF_g(v))\|_{W\to2}
\le L_{\mathrm{lip}}\|u-v\|_W,
\]
the corresponding remainder factor in (35) is
\[
\|P_{\mathrm{orb}}\widehat D\|_{2\to2}
=
\max_r\frac{s_r}{\sigma_r}.
\tag{37}
\]

In particular, for the soft projection normalization, this factor is exactly \(1\).

### M01-style single-origin specialization

Suppose there is a reference Jacobian \(J_0\) satisfying
\[
P_{\mathrm{orb}}J_0=0
\]
and
\[
\sup_g
\|\widehat D^{-1}(J_g(0)-J_0)\|_{W\to2}
\le\eta_{\mathrm{jac}}.
\]

Then
\[
\boxed{
A\le
\|P_{\mathrm{orb}}\widehat D\|_{2\to2}
\left(
\eta_{\mathrm{jac}}R_{\mathrm{ball}}
+\frac{L_{\mathrm{lip}}}{2}R_{\mathrm{ball}}^2
\right).
}
\tag{38}
\]

Thus, using the capsule's notation
\[
g(r)=\eta_{\mathrm{jac}}r+\frac{L_{\mathrm{lip}}}{2}r^2,
\]
the amplitude satisfies
\[
A\le\|P_{\mathrm{orb}}\widehat D\|_{2\to2}g(R_{\mathrm{ball}}).
\tag{39}
\]

This is the natural constant connecting the M01 uncertainty radius to the information–geometry lower bound.

### Critical audit finding

A Lipschitz bound on the Jacobian alone cannot control the linear term of a response.

Therefore, neither
\[
C_{\mathrm{sym}}(L_{\mathrm{lip}},R_{\mathrm{ball}},\widehat D)
\]
nor
\[
C'_{U(1)}(L_{\mathrm{lip}},R_{\mathrm{ball}},\widehat D)
\]
exists in the proposed generality.

One needs at least one of:

- a bound on the projected baseline Jacobian;
- a bound on the Jacobian uncertainty \(\eta_{\mathrm{jac}}\) together with a neutral reference Jacobian;
- a direct amplitude bound;
- a Lipschitz bound on the response itself, rather than only on its derivative.

If the last convention is used, namely
\[
\|F_g(u)-F_g(v)\|_2
\le L_{\mathrm{lip}}\|u-v\|_W,
\]
then
\[
A\le
L_{\mathrm{lip}}R_{\mathrm{ball}}\|P_{\mathrm{orb}}\|_{2\to2}.
\]

These different meanings of \(L_{\mathrm{lip}}\) must not be conflated.

---

# Part IV. Finite \(G_{\mathrm{sym}}\)

## 8. Correct Pinsker dependence

For probability distributions \(p,q\), let
\[
\operatorname{TV}(p,q)=\frac12\|p-q\|_1.
\]

Pinsker's inequality in nats is
\[
\operatorname{TV}(p,q)\le
\sqrt{\frac12D_{\mathrm{KL}}(p\|q)}.
\tag{40}
\]

For completeness, let \(S=\{i:p_i\ge q_i\}\), and put
\[
a=p(S),\qquad b=q(S).
\]

Then \(a-b=\operatorname{TV}(p,q)\). Coarse-graining by the indicator of \(S\) gives
\[
D_{\mathrm{KL}}(p\|q)\ge
a\ln\frac ab+(1-a)\ln\frac{1-a}{1-b}.
\]

For fixed \(b\in(0,1)\), the second derivative of the right-hand side with respect to \(a\) is
\[
\frac1a+\frac1{1-a}\ge4.
\]

Its value and first derivative vanish at \(a=b\). Hence it is at least \(2(a-b)^2\). Endpoint cases follow by continuity or infinite divergence. This proves (40).

Let \(\nu_h=P(g\in\cdot\mid\mathscr H=h)\).

Using Haar neutrality,
\[
\begin{aligned}
\mathbb E[f_\lambda(g,U)\mid\mathscr H=h]
&=
\int f_\lambda(g,\pi(h))\,d(\nu_h-\mu_G)(g)\\
&\le2A_\lambda\operatorname{TV}(\nu_h,\mu_G).
\end{aligned}
\]

Therefore,
\[
\begin{aligned}
\mathbb E f_\lambda(g,U)
&\le
\sqrt2 A_\lambda
\mathbb E\sqrt{D_{\mathrm{KL}}(\nu_{\mathscr H}\|\mu_G)}\\
&\le
A_\lambda\sqrt{2I(g;\mathscr H)}\\
&\le A_\lambda\sqrt{2\mathcal B}.
\end{aligned}
\]

The trivial amplitude bound supplies the additional cap \(A_\lambda\). Thus
\[
\boxed{
\mathbb E f_\lambda(g,U)
\le A_\lambda\min\{1,\sqrt{2\mathcal B}\}.
}
\tag{41}
\]

There is **no division by \(\ln N\)**.

The resulting bound is
\[
\boxed{
\mathbb E\ell_{F_g}^{\mathcal K}(U;b_{\mathrm{tgt}})
\ge
\left[
\Delta_{\mathrm{orb},2}^{\mathrm{joint}}
-A\min\{1,\sqrt{2\mathcal B}\}
\right]_+.
}
\tag{42}
\]

---

## 9. Sharp finite-group improvement over Pinsker

The finite uniform prior permits an exact improvement using the zero-mean amplitude constraint.

For \(N\ge2\), define
\[
\alpha_N:=\frac{2\lfloor N/2\rfloor}{N}.
\]

Thus
\[
\alpha_N=
\begin{cases}
1,&N\text{ even},\\
1-\frac1N,&N\text{ odd}.
\end{cases}
\]

Define
\[
M_N(t):=1-\alpha_N+\alpha_N\cosh t
\]
and
\[
\boxed{
\rho_N(B):=
\inf_{t>0}\frac{B+\ln M_N(t)}{t}.
}
\tag{43}
\]

For the trivial group, define \(\rho_1(B)=0\).

### Theorem 5 — Sharp finite-group centered-score inequality

Suppose
\[
g\sim\operatorname{Unif}(G_{\mathrm{sym}}),
\qquad |G_{\mathrm{sym}}|=N,
\]
and a scalar score \(f\) satisfies
\[
|f(g,u)|\le A_f,\qquad
\frac1N\sum_g f(g,u)=0
\]
for every fixed \(u\).

If \(I(g;U)\le B\), then
\[
\boxed{
\mathbb E f(g,U)\le A_f\rho_N(B).
}
\tag{44}
\]

Moreover, \(\rho_N\) is the optimal universal function for this class of centered scalar score experiments, and
\[
\boxed{
\rho_N(B)
\le
\min\{1,\sqrt{2\alpha_N B}\}.
}
\tag{45}
\]

### Proof

Assume \(A_f>0\); otherwise the result is immediate.

Fix \(u\), and write
\[
x_g=\frac{f(g,u)}{A_f}.
\]

The vector \(x\) belongs to the compact polytope
\[
\mathcal P_N=
\left\{
x\in[-1,1]^N:\sum_gx_g=0
\right\}.
\]

The convex function
\[
x\longmapsto \frac1N\sum_ge^{t x_g}
\]
attains its maximum at an extreme point of \(\mathcal P_N\).

An extreme point has at most one coordinate strictly between \(-1\) and \(1\): if two such coordinates exist, they can be perturbed in opposite directions while preserving the sum and remaining in the box.

If \(N\) is even, the zero-sum condition forces equal numbers of \(+1\) and \(-1\).

If \(N\) is odd, the only possibility is equal numbers of \(+1\) and \(-1\), together with one zero.

Hence
\[
\frac1N\sum_g e^{t x_g}\le M_N(t).
\]

Applying Theorem 4 to the normalized score proves (44).

For (45), first note that
\[
M_N(t)\le e^{\alpha_Nt^2/2}.
\tag{46}
\]

To verify this, compare the positive power-series coefficients. For \(j\ge1\), it suffices that
\[
\frac{\alpha_N}{(2j)!}
\le
\frac{\alpha_N^j}{2^j j!},
\]
equivalently
\[
(2j-1)!!\,\alpha_N^{j-1}\ge1.
\]

Since \(\alpha_N\ge2/3\) for \(N\ge2\), and
\[
(2j-1)!!\ge3^{j-1},
\]
the inequality follows.

Using (46) in (43) gives
\[
\rho_N(B)
\le \inf_{t>0}\left(\frac Bt+\frac{\alpha_Nt}{2}\right)
=\sqrt{2\alpha_N B}.
\]

Taking \(t\to\infty\) in (43) also gives \(\rho_N(B)\le1\).

It remains to prove sharpness.

Choose a function
\[
\varphi:G_{\mathrm{sym}}\longrightarrow\{-1,0,1\}
\]
having the extremal multiplicities described above. Let \(U\) be Haar-uniform and define the posterior channel
\[
P(g\mid U=u)
=
\frac{\exp(t\varphi(g-u))}{NM_N(t)},
\]
using additive group notation.

Translation invariance ensures that \(g\) is also Haar-uniform.

Take
\[
f(g,u)=A_f\varphi(g-u).
\]

Writing \(L_N(t)=\ln M_N(t)\), one obtains
\[
\frac{\mathbb E f(g,U)}{A_f}=L_N'(t)
\]
and
\[
I(g;U)=tL_N'(t)-L_N(t).
\]

The information is nondecreasing in \(t\), since its derivative is \(tL_N''(t)\ge0\). At the corresponding information level, the expression in (43) is minimized by this same \(t\), with value \(L_N'(t)\).

As \(t\to\infty\), the score approaches \(1\), and the information approaches \(\ln(2/\alpha_N)\). Above that information level one can simply retain the limiting channel.

This proves sharpness for the stated scalar score class. \(\square\)

### Even-order specialization

For even \(N\),
\[
M_N(t)=\cosh t.
\]

Define
\[
\psi(x)=
\frac{1+x}{2}\ln(1+x)
+\frac{1-x}{2}\ln(1-x),
\qquad 0\le x\le1.
\]

Then
\[
\boxed{
\rho_N(B)=
\psi^{-1}(\min\{B,\ln2\}).
}
\tag{47}
\]

Near zero,
\[
\psi(x)=\frac{x^2}{2}+O(x^4).
\]

Consequently,
\[
\rho_N(B)=\sqrt{2B}+O(B^{3/2}).
\]

More generally,
\[
\rho_N(B)=\sqrt{2\alpha_N B}+O(B^{3/2}).
\tag{48}
\]

Thus the square-root Pinsker dependence is asymptotically sharp for expected loss. Its group-order normalization in the original target is not.

---

## 10. Corrected Target Lemma 1.1, Part 1

### **PROVED_EXACT — Finite Abelian version**

Assume:

1. \(g\) is uniform on a finite Abelian group \(G_{\mathrm{sym}}\) of order \(N\).
2. The transcript satisfies the information budget (9).
3. The post-read edit satisfies (12) and \(\|U\|_W\le R_{\mathrm{ball}}\).
4. The nuisance-indexed responses satisfy (10), (11), and the uniform amplitude condition (28).
5. Hard safety holds almost surely if using the hard-safety normalization.

Then
\[
\boxed{
\begin{aligned}
\mathbb E\ell_{F_g}^{\mathcal K}(U;b_{\mathrm{tgt}})
\ge
\sup_{\lambda\in\mathcal L}
\left\{
\lambda^{\mathsf T}C-A_\lambda\rho_N(\mathcal B)
\right\}.
\end{aligned}
}
\tag{49}
\]

In particular,
\[
\boxed{
\mathbb E\ell_{F_g}^{\mathcal K}(U;b_{\mathrm{tgt}})
\ge
\left[
\Delta_{\mathrm{orb},2}^{\mathrm{joint}}
-A\rho_N(\mathcal B)
\right]_+.
}
\tag{50}
\]

A simpler closed form is
\[
\boxed{
\mathbb E\ell_{F_g}^{\mathcal K}(U;b_{\mathrm{tgt}})
\ge
\left[
\Delta_{\mathrm{orb},2}^{\mathrm{joint}}
-A\min\left\{
1,\sqrt{2\alpha_N\mathcal B}
\right\}
\right]_+.
}
\tag{51}
\]

Under the single-origin specialization (38), one may take
\[
\boxed{
A=
\|P_{\mathrm{orb}}\widehat D\|_{2\to2}
\left(
\eta_{\mathrm{jac}}R_{\mathrm{ball}}
+\frac{L_{\mathrm{lip}}}{2}R_{\mathrm{ball}}^2
\right).
}
\tag{52}
\]

### Proof

For every \(\lambda\in\mathcal L\), (24) implies
\[
\mathbb E\ell_{F_g}^{\mathcal K}
\ge \lambda^{\mathsf T}C-\mathbb E f_\lambda(g,U).
\]

By Haar neutrality, the score \(f_\lambda\) has zero uniform mean for every fixed edit. Theorem 5 and data processing therefore give
\[
\mathbb E f_\lambda(g,U)
\le A_\lambda\rho_N(\mathcal B).
\]

Taking the supremum over \(\lambda\) proves (49).

Using \(A_\lambda\le A\), together with
\[
\sup_{\lambda\in\mathcal L}\lambda^{\mathsf T}C
=\Delta_{\mathrm{orb},2}^{\mathrm{joint}},
\]
proves (50). Theorem 5 proves (51), and (38) proves (52). \(\square\)

### Can the original normalized expression be retained?

Only by introducing a group-order-dependent constant.

For \(N\ge2\), a valid bound of the original syntactic form is obtained with
\[
C_{\mathrm{sym},N}
=
A\max\left\{1,\sqrt{2\alpha_N\ln N}\right\}.
\tag{53}
\]

Indeed,
\[
A\min\{1,\sqrt{2\alpha_N\mathcal B}\}
\le
C_{\mathrm{sym},N}
\sqrt{\min\left\{1,\frac{\mathcal B}{\ln N}\right\}}.
\]

For large \(N\), the necessary growth is \(\Theta(\sqrt{\ln N})\) even for uniformly bounded centered scores.

Introducing the normalized entropy denominator therefore does not provide a genuine stronger geometric obstruction.

---

## 11. EXPLICIT_COUNTEREXAMPLE — The original finite-group normalization

Let
\[
G_{\mathrm{sym}}=C_{2N},
\qquad
g\sim\operatorname{Unif}(C_{2N}),
\]
and define the order-two character
\[
\chi(g)=(-1)^g.
\]

Take one objective orbit with two coordinates:
\[
O_1=\{1,2\}.
\]

The group may act on these coordinates through the quotient \(C_{2N}\to C_2\), swapping them for odd group elements.

Choose
\[
m_{\mathrm{obj}}=2,\quad m_{\mathrm{prot}}=0,
\]
\[
W=1,\quad R_{\mathrm{ball}}=1,\quad
\widehat D=I_2,
\]
\[
F_g(u)=\chi(g)(u,u),
\qquad
b_{\mathrm{tgt}}=(1,1).
\]

The Jacobian is constant in \(u\), so
\[
L_{\mathrm{lip}}=0.
\]

Haar neutrality holds:
\[
\frac1{2N}\sum_g F_g(u)=0.
\]

There is a single binary read
\[
Z_1=\chi(g),
\]
with information
\[
I(g;Z_1)=\ln2.
\]

Choose
\[
U=Z_1.
\]

Then
\[
F_g(U)=(1,1)
\]
for every \(g\), hence
\[
\ell_{F_g}^{\mathcal K}(U;b_{\mathrm{tgt}})=0.
\]

But the capsule's original obstruction is
\[
\Delta_{\mathrm{orb}}^{\mathrm{joint}}
=\frac{|1+1|}{1+1}=1.
\]

Its proposed inequality would imply
\[
0\ge
1-C_{\mathrm{sym}}(0,1,I_2)
\sqrt{\frac{\ln2}{\ln(2N)}}.
\]

For any finite group-independent constant \(C_{\mathrm{sym}}(0,1,I_2)\), this fails for sufficiently large \(N\).

The example is compatible with an independent archive experiment having any fixed finite information cost; that cost does not change the divergence as \(N\to\infty\).

**Interpretation:** a decoder need not identify the entire nuisance group. It may need only a single quotient character. The residual entropy can be arbitrarily large while the relevant obstruction is completely removed.

---

## 12. EXPLICIT_COUNTEREXAMPLE — \(L_{\mathrm{lip}}\) alone cannot determine the amplitude

Keep \(G_{\mathrm{sym}}=C_2\), and replace the preceding response and target by
\[
F_g(u)=a\chi(g)(u,u),
\qquad b_{\mathrm{tgt}}=(a,a),
\]
where \(a>0\) is arbitrary.

Again
\[
L_{\mathrm{lip}}=0,\qquad R_{\mathrm{ball}}=1,\qquad
\widehat D=I_2.
\]

The single-bit read achieves zero loss.

However,
\[
\Delta_{\mathrm{orb}}^{\mathrm{joint}}=a.
\]

Any claimed bound with a constant depending only on \(L_{\mathrm{lip}},R_{\mathrm{ball}},\widehat D\) would require
\[
C_{\mathrm{sym}}(0,1,I_2)\ge a
\]
for every \(a>0\), which is impossible.

This obstruction persists even for a fixed group of order two. It is independent of the erroneous \(\ln N\) normalization.

---

# Part V. Stronger guarantees for almost-sure and high-probability success

The original target says that the encoder-tree pair achieves
\[
\ell_F^{\mathcal K}(u;b_{\mathrm{tgt}})\le\tau_{\mathrm{M01}}.
\]

This must be distinguished from an expected-loss guarantee.

The square-root bound is optimal for general expected loss, but a stronger rate can be obtained for almost-sure success.

## 13. Exact binary success-event inequality

For a fixed edit \(u\), define the successful nuisance set
\[
S_\tau(u)
=
\left\{
g:
\ell_{F_g}^{\mathcal K}(u;b_{\mathrm{tgt}})\le\tau,
\quad
F_{g,\mathrm{prot}}(u)\ge-\tau_{\mathrm{reg}}\mathbf1
\right\}.
\]

Put
\[
s(\tau):=\sup_{u\in U_{\mathrm{act}}}\mu_G(S_\tau(u)).
\]

For \(a,b\in[0,1]\), write
\[
d_{\mathrm{bin}}(a\|b)
=
a\ln\frac ab+
(1-a)\ln\frac{1-a}{1-b}.
\]

### Theorem 6 — Information required for successful editing

If
\[
\Pr\{g\in S_\tau(U)\}\ge1-\delta_{\mathrm{err}},
\]
then, whenever \(s(\tau)<1-\delta_{\mathrm{err}}\),
\[
\boxed{
\mathcal B\ge
d_{\mathrm{bin}}(1-\delta_{\mathrm{err}}\|s(\tau)).
}
\tag{54}
\]

In particular, for almost-sure success,
\[
\boxed{
s(\tau)\ge e^{-\mathcal B}.
}
\tag{55}
\]

### Proof

Let \(P=P_{g,U}\), \(Q=\mu_G\otimes P_U\), and let
\[
E=\{(g,u):g\in S_\tau(u)\}.
\]

Then
\[
P(E)\ge1-\delta_{\mathrm{err}}
\]
and
\[
Q(E)
=
\int \mu_G(S_\tau(u))\,dP_U(u)
\le s(\tau).
\]

Coarse-graining the relative entropy by the indicator of \(E\) gives
\[
\mathcal B\ge D_{\mathrm{KL}}(P\|Q)
\ge d_{\mathrm{bin}}(P(E)\|Q(E)).
\]

For \(P(E)>Q(E)\), the binary divergence increases in its first argument and decreases in its second argument. This proves (54).

If \(P(E)=1\), the binary divergence reduces to \(-\ln Q(E)\). Thus \(Q(E)\ge e^{-\mathcal B}\), and (55) follows. \(\square\)

### Corollary — Strong almost-sure obstruction

Choose \(\lambda\in\mathcal L\) and put
\[
x=\lambda^{\mathsf T}C-\tau.
\]

Suppose \(x>0\). On \(S_\tau(u)\), the orbit inequality implies
\[
f_\lambda(g,u)\ge x.
\]

Since \(f_\lambda\ge-A_\lambda\) and has Haar mean zero,
\[
0
\ge
p x-(1-p)A_\lambda,
\qquad
p=\mu_G(S_\tau(u)).
\]

Hence
\[
p\le\frac{A_\lambda}{A_\lambda+x}.
\]

Combining with (55) gives
\[
x\le A_\lambda(e^{\mathcal B}-1).
\]

The amplitude bound also gives \(x\le A_\lambda\). Therefore
\[
\boxed{
\tau_{\mathrm{M01}}
\ge
\left[
\Delta_{\mathrm{orb},2}^{\mathrm{joint}}
-
A\min\{1,e^{\mathcal B}-1\}
\right]_+.
}
\tag{56}
\]

For finite \(N\), the success probability is an integer multiple of \(1/N\), yielding the stronger discrete correction
\[
\boxed{
\tau_{\mathrm{M01}}
\ge
\left[
\Delta_{\mathrm{orb},2}^{\mathrm{joint}}
-
A\min\left\{
1,\frac{N}{\lceil Ne^{-\mathcal B}\rceil}-1
\right\}
\right]_+.
}
\tag{57}
\]

In particular, if
\[
\mathcal B<\ln\frac{N}{N-1},
\]
then almost-sure success requires
\[
\tau_{\mathrm{M01}}\ge
\Delta_{\mathrm{orb},2}^{\mathrm{joint}}.
\]

This is stronger than a Pinsker bound in the small-information regime: the universal correction for almost-sure success is \(O(\mathcal B)\), not merely \(O(\sqrt{\mathcal B})\).

---

# Part VI. Continuous \(U(1)\)

## 14. A representation-theoretic qualification

There is an additional issue with the continuous-group formulation.

If \(U(1)\) genuinely acts by permutations on a finite coordinate set \(E\), then every orbit is a singleton.

For a continuous action this follows immediately because a continuous image of a connected group in a finite discrete group must be trivial.

Even without imposing continuity on the action, \(U(1)\) is divisible. Let
\[
\phi:U(1)\to S_E
\]
be a homomorphism, and let \(m\) be an exponent of \(S_E\). Given \(g\in U(1)\), choose \(h\in U(1)\) with \(h^m=g\). Then
\[
\phi(g)=\phi(h)^m=1.
\]

Thus a nontrivial continuous-symmetry version of the capsule must use at least one of:

- a continuous waveform domain with finite-dimensional response coordinates;
- a non-permutation linear representation of \(U(1)\);
- an infinite orbit index space with an integral analogue of the orbit functional;
- a finite subgroup \(C_M\) acting on the finite coordinate bank.

The following circular information theorem applies to the first two interpretations once the Haar-neutral score condition has been established.

---

## 15. Exact circular posterior rate-distortion envelope

Let
\[
g\sim\operatorname{Unif}([0,2\pi))
\]
with endpoints identified.

Define the conditional first circular moment
\[
m_{\mathscr H}:=\mathbb E[e^{ig}\mid\mathscr H],
\qquad
\rho_{\mathscr H}:=|m_{\mathscr H}|.
\]

The circular posterior dispersion is
\[
D_{\mathrm{circ}}:=\mathbb E[1-\rho_{\mathscr H}].
\]

Introduce
\[
Z(\kappa)=\frac1{2\pi}\int_0^{2\pi}
e^{\kappa\cos\theta}\,d\theta
\]
and
\[
r(\kappa):=\frac{Z'(\kappa)}{Z(\kappa)}.
\]

Equivalently,
\[
Z(\kappa)=I_0(\kappa),\qquad
r(\kappa)=\frac{I_1(\kappa)}{I_0(\kappa)},
\]
where \(I_0,I_1\) are modified Bessel functions.

Define the information function
\[
\mathcal J(\kappa)
=
\kappa r(\kappa)-\ln Z(\kappa).
\tag{58}
\]

Since
\[
r'(\kappa)=
\operatorname{Var}_{\nu_\kappa}(\cos\theta)>0,
\]
where
\[
d\nu_\kappa(\theta)
=
\frac{e^{\kappa\cos\theta}}{Z(\kappa)}\,d\mu_{U(1)}(\theta),
\]
we have
\[
\mathcal J'(\kappa)=\kappa r'(\kappa)>0
\quad(\kappa>0).
\]

Also \(\mathcal J(0)=0\), and \(\mathcal J(\kappa)\to\infty\) as \(\kappa\to\infty\).

For the latter claim, \(\nu_\kappa\) concentrates on every fixed arc around zero. Coarse-graining its divergence against Haar measure using such an arc gives a limiting lower bound equal to the logarithm of the reciprocal arc measure. Letting the arc measure tend to zero proves divergence.

Hence, for every \(B\ge0\), there is a unique \(\kappa_B\ge0\) satisfying
\[
\mathcal J(\kappa_B)=B.
\]

Define
\[
\boxed{
\rho_{\mathrm{circ}}(B):=r(\kappa_B).
}
\tag{59}
\]

### Theorem 7 — Exact first-moment envelope

If
\[
I(g;\mathscr H)\le B,
\]
then
\[
\boxed{
\mathbb E\rho_{\mathscr H}
\le \rho_{\mathrm{circ}}(B).
}
\tag{60}
\]

Equivalently,
\[
\boxed{
D_{\mathrm{circ}}
\ge1-\rho_{\mathrm{circ}}(B).
}
\tag{61}
\]

This envelope is sharp.

### Proof

Fix a posterior \(\nu_h\), and choose an angle \(\phi_h\) such that
\[
e^{i\phi_h}
=
\frac{\int e^{ig}\,d\nu_h(g)}
{\left|\int e^{ig}\,d\nu_h(g)\right|}
\]
whenever the denominator is nonzero. Choose any \(\phi_h\) otherwise.

Then
\[
\int\cos(g-\phi_h)\,d\nu_h(g)=\rho_h.
\]

For every \(\kappa\ge0\), nonnegativity of relative entropy against the rotated von Mises distribution gives
\[
D_{\mathrm{KL}}(\nu_h\|\mu_{U(1)})
\ge \kappa\rho_h-\ln Z(\kappa).
\]

Averaging over \(h\),
\[
I(g;\mathscr H)
\ge
\kappa\mathbb E\rho_{\mathscr H}-\ln Z(\kappa).
\]

For \(\kappa=\kappa_B>0\),
\[
B
\ge\kappa_B\mathbb E\rho_{\mathscr H}
-\ln Z(\kappa_B).
\]

By the defining equation for \(\kappa_B\),
\[
B=\kappa_Br(\kappa_B)-\ln Z(\kappa_B),
\]
so
\[
\mathbb E\rho_{\mathscr H}\le r(\kappa_B).
\]

The case \(B=0\) follows from independence.

For sharpness, take a Haar-uniform random center \(\Phi\) and conditionally sample \(g\) from
\[
\frac{dP_{g\mid\Phi=\phi}}{d\mu_{U(1)}}(\theta)
=
\frac{e^{\kappa_B\cos(\theta-\phi)}}{Z(\kappa_B)}.
\]

The marginal of \(g\) is Haar by rotation invariance,
\[
I(g;\Phi)=\mathcal J(\kappa_B)=B,
\]
and every posterior has first-moment magnitude \(r(\kappa_B)\). Thus equality is attained. \(\square\)

---

## 16. Optimal exponential circular dispersion constant

Target Lemma 1.1 proposes
\[
D_{\mathrm{circ}}\ge c_{\mathrm{circ}}e^{-2B}.
\]

This is valid for a suitable constant, but the best constant is not arbitrary.

### Theorem 8 — Optimal universal exponential constant

Define
\[
\boxed{
c_{\mathrm{circ}}^*
=
\min_{\kappa\ge0}
(1-r(\kappa))
\exp\left(2\mathcal J(\kappa)\right).
}
\tag{62}
\]

Then
\[
\boxed{
D_{\mathrm{circ}}\ge
c_{\mathrm{circ}}^* e^{-2I(g;\mathscr H)}.
}
\tag{63}
\]

The constant is optimal. Its unique minimizer \(\kappa_*\in(1/2,1)\) is characterized by
\[
\boxed{
2\kappa_*(1-r(\kappa_*))=1.
}
\tag{64}
\]

### Proof

Theorem 7 shows that the largest possible constant is exactly the infimum in (62). It remains to locate its minimum.

Integration by parts gives
\[
0=\int_0^{2\pi}
\frac{d}{d\theta}
\left(\sin\theta\,e^{\kappa\cos\theta}\right)d\theta,
\]
and therefore
\[
r(\kappa)
=
\kappa\mathbb E_{\nu_\kappa}\sin^2\theta.
\]

Consequently,
\[
r'(\kappa)
=
1-\frac{r(\kappa)}{\kappa}-r(\kappa)^2.
\tag{65}
\]

Set
\[
L(\kappa)
=
\ln(1-r(\kappa))+2\mathcal J(\kappa).
\]

Differentiating,
\[
L'(\kappa)
=
r'(\kappa)
\left(
2\kappa-\frac1{1-r(\kappa)}
\right).
\]

Since \(r'(\kappa)>0\), the sign of \(L'\) is the sign of
\[
q(\kappa)=2\kappa(1-r(\kappa))-1.
\]

Clearly \(q(1/2)<0\).

Moreover, \(r(1)<1/2\). One way to see this is to use the positive power series
\[
Z(\kappa)=
\sum_{j=0}^\infty\frac{(\kappa^2/4)^j}{(j!)^2}
\]
and
\[
\frac{Z'(\kappa)}{\kappa}
=
\frac12\sum_{j=0}^\infty
\frac{(\kappa^2/4)^j}{j!(j+1)!}.
\]

At \(\kappa=1\), the latter sum is strictly less than \(Z(1)/2\). Hence \(q(1)>0\).

At any zero of \(q\),
\[
r(\kappa)=1-\frac1{2\kappa}.
\]

Substituting this into (65) gives
\[
r'(\kappa)=\frac1{4\kappa^2}.
\]

Therefore,
\[
q'(\kappa)
=
2(1-r(\kappa))-2\kappa r'(\kappa)
=
\frac1{2\kappa}>0
\]
at every zero.

Thus every zero is a strict crossing from negative to positive. There can be only one, and it lies in \((1/2,1)\). This is the unique minimizer of \(L\), proving (62)–(64).

Sharpness follows from the equality channels of Theorem 7. \(\square\)

### Important correction concerning \(c_{\mathrm{circ}}=1\)

The inequality
\[
D_{\mathrm{circ}}\ge e^{-2B}
\]
is false.

For small \(B\), the Bessel expansions give
\[
\rho_{\mathrm{circ}}(B)=\sqrt B+O(B^{3/2}).
\]

Thus the sharp dispersion behaves as
\[
1-\sqrt B+O(B^{3/2}),
\]
whereas
\[
e^{-2B}=1-2B+O(B^2).
\]

The first expression is smaller for sufficiently small positive \(B\).

There is, however, a clean unit-constant result for the **squared moment**.

---

## 17. Squared circular dispersion inequality

### Theorem 9

For a uniform circular nuisance,
\[
\boxed{
\mathbb E\left[
1-\left|\mathbb E[e^{ig}\mid\mathscr H]\right|^2
\right]
\ge e^{-2I(g;\mathscr H)}.
}
\tag{66}
\]

In particular,
\[
\boxed{
\mathbb E\rho_{\mathscr H}
\le
\sqrt{1-e^{-2I(g;\mathscr H)}}.
}
\tag{67}
\]

### Proof

Define the scalar rate function
\[
J(x)=\sup_{\kappa\ge0}
\{\kappa x-\ln Z(\kappa)\},
\qquad 0\le x<1.
\]

The maximizing \(\kappa\) satisfies \(x=r(\kappa)\), and
\[
J'(x)=\kappa.
\]

Equation (65) and \(r'(\kappa)>0\) imply
\[
1-r(\kappa)^2>\frac{r(\kappa)}{\kappa}.
\]

Hence
\[
\kappa>\frac{x}{1-x^2}.
\]

Integrating from \(0\) to \(x\) gives
\[
J(x)\ge-\frac12\ln(1-x^2).
\]

For every posterior \(\nu_h\),
\[
D_{\mathrm{KL}}(\nu_h\|\mu_{U(1)})
\ge J(\rho_h)
\ge-\frac12\ln(1-\rho_h^2).
\]

Equivalently,
\[
1-\rho_h^2
\ge e^{-2D_{\mathrm{KL}}(\nu_h\|\mu_{U(1)})}.
\]

Average this inequality and apply Jensen's inequality to the convex function \(x\mapsto e^{-2x}\):
\[
\mathbb E(1-\rho_{\mathscr H}^2)
\ge e^{-2I(g;\mathscr H)}.
\]

Finally,
\[
\mathbb E\rho_{\mathscr H}
\le\sqrt{\mathbb E\rho_{\mathscr H}^2}
\]
proves (67). \(\square\)

The distinction between (63) and (66) is important:

- the optimal constant for the unsquared dispersion is \(c_{\mathrm{circ}}^*<1\);
- the squared dispersion admits constant \(1\).

---

# Part VII. Corrected Target Lemma 1.1, Part 2

## 18. The missing harmonic hypothesis

A posterior first circular moment controls first-harmonic responses. It does not, by itself, control arbitrary \(U(1)\)-dependent response functions.

The appropriate first-harmonic compatibility condition is
\[
\boxed{
f_\lambda(g,u)
=
a_\lambda(u)\cos g+b_\lambda(u)\sin g
}
\tag{68}
\]
for every \(\lambda\in\mathcal L\) and admissible edit \(u\).

Assume
\[
\sqrt{a_\lambda(u)^2+b_\lambda(u)^2}
\le A_\lambda.
\tag{69}
\]

For a pure first-harmonic response, (69) is exactly the same amplitude bound as (28).

### **PROVED_EXACT — Continuous first-harmonic version**

Under the information budget (9), Haar neutrality, and first-harmonic conditions (68)–(69),
\[
\boxed{
\begin{aligned}
\mathbb E\ell_{F_g}^{\mathcal K}(U;b_{\mathrm{tgt}})
\ge
\sup_{\lambda\in\mathcal L}
\left\{
\lambda^{\mathsf T}C-
A_\lambda\rho_{\mathrm{circ}}(\mathcal B)
\right\}.
\end{aligned}
}
\tag{70}
\]

In particular,
\[
\boxed{
\mathbb E\ell_{F_g}^{\mathcal K}(U;b_{\mathrm{tgt}})
\ge
\left[
\Delta_{\mathrm{orb},2}^{\mathrm{joint}}
-
A\rho_{\mathrm{circ}}(\mathcal B)
\right]_+.
}
\tag{71}
\]

Two explicit relaxations are
\[
\boxed{
\mathbb E\ell_{F_g}^{\mathcal K}(U;b_{\mathrm{tgt}})
\ge
\left[
\Delta_{\mathrm{orb},2}^{\mathrm{joint}}
-
A(1-c_{\mathrm{circ}}^*e^{-2\mathcal B})
\right]_+
}
\tag{72}
\]
and
\[
\boxed{
\mathbb E\ell_{F_g}^{\mathcal K}(U;b_{\mathrm{tgt}})
\ge
\left[
\Delta_{\mathrm{orb},2}^{\mathrm{joint}}
-
A\sqrt{1-e^{-2\mathcal B}}
\right]_+.
}
\tag{73}
\]

The exact factor in (71) is stronger than either relaxation.

### Proof

Condition on the transcript. Since \(U=\pi(\mathscr H)\),
\[
\begin{aligned}
\mathbb E[f_\lambda(g,U)\mid\mathscr H]
&=
a_\lambda(U)\mathbb E[\cos g\mid\mathscr H]\\
&\quad+
b_\lambda(U)\mathbb E[\sin g\mid\mathscr H].
\end{aligned}
\]

Cauchy–Schwarz and (69) imply
\[
\mathbb E[f_\lambda(g,U)\mid\mathscr H]
\le A_\lambda
\left|\mathbb E[e^{ig}\mid\mathscr H]\right|.
\]

Theorem 7 gives
\[
\mathbb E f_\lambda(g,U)
\le A_\lambda\rho_{\mathrm{circ}}(\mathcal B).
\]

Combining with the orbit support inequality and optimizing over \(\lambda\) proves (70)–(71).

Theorem 8 proves (72), and Theorem 9 proves (73). \(\square\)

### Exact constant \(C'_{U(1)}\)

Under the single-origin specialization,
\[
\boxed{
C'_{U(1)}
=
\|P_{\mathrm{orb}}\widehat D\|_{2\to2}
\left(
\eta_{\mathrm{jac}}R_{\mathrm{ball}}
+\frac{L_{\mathrm{lip}}}{2}R_{\mathrm{ball}}^2
\right)
}
\tag{74}
\]
is admissible in (73).

With the soft orbit normalization,
\[
\boxed{
C'_{U(1)}
=
\eta_{\mathrm{jac}}R_{\mathrm{ball}}
+\frac{L_{\mathrm{lip}}}{2}R_{\mathrm{ball}}^2.
}
\tag{75}
\]

These are sufficient constants obtained directly from the Taylor envelope. The exact model-dependent constant remains the amplitude defined by (28).

---

## 19. General \(U(1)\) case without first-harmonic compatibility

For arbitrary bounded centered responses, the following universal function replaces \(\rho_{\mathrm{circ}}\):
\[
\boxed{
\rho_{\mathrm{bd}}(B)
:=
\inf_{t>0}\frac{B+\ln\cosh t}{t}.
}
\tag{76}
\]

Equivalently,
\[
\rho_{\mathrm{bd}}(B)
=\psi^{-1}(\min\{B,\ln2\}).
\]

### Theorem 10

For arbitrary Haar-neutral bounded scalar scores,
\[
\boxed{
\mathbb E\ell_{F_g}^{\mathcal K}(U;b_{\mathrm{tgt}})
\ge
\left[
\Delta_{\mathrm{orb},2}^{\mathrm{joint}}
-
A\rho_{\mathrm{bd}}(\mathcal B)
\right]_+.
}
\tag{77}
\]

This is sharp as a universal centered-amplitude transfer bound on an atomless Haar probability space.

### Proof

For \(x\in[-1,1]\), convexity of the exponential gives its secant bound
\[
e^{tx}
\le
\frac{1+x}{2}e^t+\frac{1-x}{2}e^{-t}.
\]

If \(x=f_\lambda(g,u)/A_\lambda\) has Haar mean zero, integration yields
\[
\int e^{tx}\,d\mu_G
\le \cosh t.
\]

Theorem 4 proves (77).

Sharpness is attained by a score taking the values \(+1\) and \(-1\) on two equal-measure portions of the circle and the translated exponential-tilt construction of Theorem 5. \(\square\)

### Higher harmonics

If
\[
f_\lambda(g,u)
=
\sum_{j=1}^{J}
\operatorname{Re}\bigl(a_{\lambda,j}(u)e^{ijg}\bigr),
\]
with
\[
|a_{\lambda,j}(u)|\le A_{\lambda,j},
\]
then
\[
\mathbb E f_\lambda(g,U)
\le
\sum_{j=1}^J
A_{\lambda,j}
\mathbb E
\left|
\mathbb E[e^{ijg}\mid\mathscr H]
\right|.
\]

Since \(jg\bmod2\pi\) is itself Haar-uniform and is a deterministic function of \(g\),
\[
I(jg\bmod2\pi;\mathscr H)
\le I(g;\mathscr H).
\]

Thus
\[
\boxed{
\mathbb E f_\lambda(g,U)
\le
\rho_{\mathrm{circ}}(\mathcal B)
\sum_{j=1}^J A_{\lambda,j}.
}
\tag{78}
\]

This provides a rigorous spectral generalization of (70). It can be improved further if the joint geometry of the Fourier coefficients is known.

---

## 20. EXPLICIT_COUNTEREXAMPLE — Circular first-moment dispersion does not control higher harmonics

Take
\[
g\sim\operatorname{Unif}([0,2\pi)),
\qquad
u=(u_1,u_2),\qquad \|u\|_2\le1.
\]

Define
\[
F_g(u)=a(\cos(2g)u_1+\sin(2g)u_2),
\qquad
b_{\mathrm{tgt}}=a,
\]
with \(a>0\).

Here
\[
m_{\mathrm{obj}}=1,\qquad
m_{\mathrm{prot}}=0,\qquad
\widehat D=1.
\]

The map is linear in \(u\), and therefore
\[
L_{\mathrm{lip}}=0.
\]

It is continuous in \(g\) and Haar-neutral.

Let the read return the index of the quadrant containing
\[
\theta=2g\bmod 2\pi.
\]

There are four possible outputs, so
\[
I(g;Z)=\ln4.
\]

Conditioned on any output, the posterior of \(g\) is invariant under
\[
g\mapsto g+\pi.
\]

Therefore
\[
\mathbb E[e^{ig}\mid Z]=0
\]
for every output. The posterior first-moment dispersion is exactly \(1\), its maximum possible value.

Nevertheless, let \(c_Z\) be the center of the reported quadrant and choose
\[
U=(\cos c_Z,\sin c_Z).
\]

Then
\[
F_g(U)=a\cos(2g-c_Z)\ge\frac a{\sqrt2}.
\]

Consequently,
\[
\ell_{F_g}^{\mathcal K}(U;b_{\mathrm{tgt}})
\le a\left(1-\frac1{\sqrt2}\right)
\]
for every nuisance realization.

Thus maximal first-moment dispersion is compatible with substantial removal of the orbit obstruction.

Moreover, because \(a\) can be arbitrarily large with \(L_{\mathrm{lip}}=0\), this also contradicts a purported universal \(C'_{U(1)}(L_{\mathrm{lip}},R_{\mathrm{ball}},\widehat D)\).

---

## 21. Almost-sure continuous first-harmonic refinement

For a pure first-harmonic score
\[
f_\lambda(g,u)
=a(u)\cos(g-\phi(u)),
\qquad
0\le a(u)\le A_\lambda,
\]
and \(x>0\),
\[
\mu_{U(1)}\{g:f_\lambda(g,u)\ge x\}
\le
\frac1\pi\arccos(x/A_\lambda)
\]
when \(x\le A_\lambda\).

Taking
\[
x=\lambda^{\mathsf T}C-\tau_{\mathrm{M01}},
\]
the almost-sure success inequality (55) implies
\[
e^{-\mathcal B}
\le
\frac1\pi\arccos(x/A_\lambda).
\]

Therefore, if \(x>0\),
\[
x\le A_\lambda\cos(\pi e^{-\mathcal B}).
\]

The positive part handles the regime where the cosine is nonpositive. We obtain the further strengthening
\[
\boxed{
\tau_{\mathrm{M01}}
\ge
\left[
\Delta_{\mathrm{orb},2}^{\mathrm{joint}}
-
A[\cos(\pi e^{-\mathcal B})]_+
\right]_+.
}
\tag{79}
\]

In particular, almost-sure first-harmonic improvement is impossible when
\[
\mathcal B\le\ln2.
\]

This statement concerns uniform success over the actual experiment; it is not true for merely expected success.

---

# Part VIII. The actual four-way archive–read–symmetry–cone tradeoff

## 22. Correct composition with \(K^*\)

The archive-recovery result and the information–geometry result can be combined, but only in the correct direction.

Suppose the same admissible encoder-tree pair satisfies both:
\[
D_k\le b_{\mathrm{L2}}+\tau_{\mathrm{L2}}
\]
and
\[
\mathbb E\ell_{F_g}^{\mathcal K}(U;b_{\mathrm{tgt}})
\le\tau_{\mathrm{M01}}.
\]

By definition,
\[
k_{\mathrm{read}}
\ge K^*(\varepsilon_{\mathrm{arch}},\tau_{\mathrm{L2}}).
\tag{80}
\]

In the finite case define
\[
x_\lambda:=
\frac{[\lambda^{\mathsf T}C-\tau_{\mathrm{M01}}]_+}
{A_\lambda},
\]
with the convention that a positive numerator and zero amplitude make the requirement infeasible.

Define
\[
\mathcal R_N(x)
=
\sup_{t\ge0}\{tx-\ln M_N(t)\}
\]
and
\[
\mathcal R_{\mathrm{req}}
:=
\sup_{\lambda\in\mathcal L}\mathcal R_N(x_\lambda).
\]

Theorem 5 implies the necessary information requirement
\[
\mathcal B\ge\mathcal R_{\mathrm{req}}.
\tag{81}
\]

For the first-harmonic \(U(1)\) model, replace \(\mathcal R_N\) by
\[
\mathcal R_{\mathrm{circ}}(x)
=
\sup_{\kappa\ge0}
\{\kappa x-\ln Z(\kappa)\}.
\]

Combining (80)–(81), when \(\bar I_{\mathrm{sym}}>0\),
\[
\boxed{
k_{\mathrm{read}}
\ge
\max\left\{
K^*(\varepsilon_{\mathrm{arch}},\tau_{\mathrm{L2}}),
\left\lceil
\frac{
[\mathcal R_{\mathrm{req}}
-b_{\mathrm{bits}}\ln2-\delta_{\mathrm{ref}}]_+
}{
\bar I_{\mathrm{sym}}
}
\right\rceil
\right\}.
}
\tag{82}
\]

This is the cleanest rigorous four-way necessary condition available from the supplied hypotheses.

A more elementary, slightly weaker version follows from (51):
\[
\boxed{
k_{\mathrm{read}}\bar I_{\mathrm{sym}}
\ge
\left[
\frac{
[\Delta_{\mathrm{orb},2}^{\mathrm{joint}}
-\tau_{\mathrm{M01}}]_+^2
}{
2\alpha_N A^2
}
-b_{\mathrm{bits}}\ln2-\delta_{\mathrm{ref}}
\right]_+.
}
\tag{83}
\]

When \(\bar I_{\mathrm{sym}}=0\), the corresponding information requirement must be met by the archive and any justified reference correction alone.

### Why the original proposed Step 3 does not work

From
\[
k_{\mathrm{read}}\ge K^*
\]
one cannot infer an upper bound
\[
I(g;\mathscr H)
\le b_{\mathrm{bits}}\ln2+K^*\bar I_{\mathrm{sym}}+\delta_0
\]
for a tree of arbitrary greater depth.

The inequality goes in the opposite direction.

Similarly,
\[
G_{\mathrm{greedy}}
\ge \frac{k_{\mathrm{read}}}{n_{\mathrm{col}}}
(O_{\mathrm{opt}}-\delta_0)
\]
is an **achievable information lower bound**, not a nuisance-information upper bound.

It also may concern \(T_{\mathrm{lat}}\), rather than \(g\).

The 4-KL archive identity
\[
\Sigma_{\mathrm{KL}}^{(4)}
\le2n_{\mathrm{word}}\Lambda_{\mathrm{L2}}
\varepsilon_{\mathrm{arch}}-2\Delta H
\]
remains valid as an archive-side restriction under its original hypotheses. No inequality identifying that quantity with \(I(g;\mathscr H)\) follows from the supplied setup.

A fully nonseparable four-way law therefore requires an additional source–nuisance coupling theorem. Otherwise (82) is a maximum of two necessary resource requirements, not a synergistic law.

---

# Part IX. PROVED_EXACT — Corrected Target Lemma 1.2

## 23. Explicit minimax conventions

The underlying order of quantifiers matters critically.

For this section define, over a fixed post-read compatible family \(\mathcal V_{\mathrm{compat}}\),
\[
\boxed{
v_-:=
\inf_{F\in\mathcal V_{\mathrm{compat}}}
\min_{\|u\|_W\le R_{\mathrm{ball}}}
\ell_F^{\mathcal K}(u;b_{\mathrm{tgt}}),
}
\tag{84}
\]
\[
\boxed{
v_*:=
\sup_{F\in\mathcal V_{\mathrm{compat}}}
\min_{\|u\|_W\le R_{\mathrm{ball}}}
\ell_F^{\mathcal K}(u;b_{\mathrm{tgt}}),
}
\tag{85}
\]
and
\[
\boxed{
v_+:=
\min_{\|u\|_W\le R_{\mathrm{ball}}}
\sup_{F\in\mathcal V_{\mathrm{compat}}}
\ell_F^{\mathcal K}(u;b_{\mathrm{tgt}}).
}
\tag{86}
\]

Then
\[
v_-\le v_*\le v_+.
\]

Under these conventions:

- \(v_*\) allows the edit to depend on the actual compatible model.
- \(v_+\) requires a single edit robust against every remaining compatible model.

If the policy has only the transcript, rather than the actual post-read model, then \(v_+\), not merely \(v_*\), is the operational robust certification value.

---

## 24. Signed conic geometry

Write
\[
R:=R_{\mathrm{ball}}.
\]

Let \(A\) be the nominal whitened Jacobian, and let
\[
x=
\begin{pmatrix}
D_t^{-1}(b_{\mathrm{tgt}}-F_{\mathrm{obj}}(0))\\[2mm]
D_p^{-1}(-\tau_{\mathrm{reg}}\mathbf1-F_{\mathrm{prot}}(0))
\end{pmatrix}.
\]

Define the whitened model error
\[
e_F(u)
=
\widehat D^{-1}(F(u)-F(0))-Au.
\tag{87}
\]

Let
\[
\mathcal C_0=
\{0\}^{m_{\mathrm{obj}}}\times
\mathbb R_{\le0}^{m_{\mathrm{prot}}}.
\]

Then
\[
\ell_F^{\mathcal K}(u;b_{\mathrm{tgt}})
=
\operatorname{dist}_2(x-Au-e_F(u),\mathcal C_0).
\tag{88}
\]

Write
\[
p(y):=\operatorname{dist}_2(y,\mathcal C_0).
\]

Explicitly,
\[
p(y)=
\left(
\|y_{\mathrm{obj}}\|_2^2+
\|[y_{\mathrm{prot}}]_+\|_2^2
\right)^{1/2}.
\]

Define
\[
\mathcal Z_{\mathcal K}
=
\left\{
z:\|z\|_2\le1,\quad z_{\mathrm{prot}}\ge0
\right\}
\]
and its unit section
\[
\mathcal S_{\mathcal K}
=
\left\{
z:\|z\|_2=1,\quad z_{\mathrm{prot}}\ge0
\right\}.
\]

By Cauchy–Schwarz and coordinatewise projection,
\[
p(y)=\max_{z\in\mathcal Z_{\mathcal K}}\langle z,y\rangle.
\tag{89}
\]

For \(z\in\mathcal S_{\mathcal K}\), set
\[
\alpha_z:=\langle z,x\rangle,
\qquad
a_z:=\|A^{\mathsf T}z\|_{W^{-1}}.
\]

The signed radial support quantity used below is
\[
\boxed{
d_{\mathcal K}(r):=
\max_{z\in\mathcal S_{\mathcal K}}
\left\{
\alpha_z-ra_z
\right\}.
}
\tag{90}
\]

This signed definition is essential. Ordinary Euclidean distance cannot be negative.

### Theorem 11 — Exact nominal radial distance

For every \(r\ge0\),
\[
\boxed{
\min_{\|u\|_W\le r}p(x-Au)
=[d_{\mathcal K}(r)]_+.
}
\tag{91}
\]

### Proof

The compact convex edit ball and compact convex dual ball permit the linear minimax interchange:
\[
\begin{aligned}
\min_{\|u\|_W\le r}p(x-Au)
&=
\min_{\|u\|_W\le r}
\max_{z\in\mathcal Z_{\mathcal K}}
\langle z,x-Au\rangle\\
&=
\max_{z\in\mathcal Z_{\mathcal K}}
\left(
\langle z,x\rangle-
r\|A^{\mathsf T}z\|_{W^{-1}}
\right).
\end{aligned}
\]

For completeness, this finite-dimensional minimax identity follows from separation. For a continuous function convex in \(u\) and affine in \(z\), choose a number strictly below \(\min_u\max_z f(u,z)\). Compactness provides finitely many \(z_i\) such that at every \(u\), at least one \(f(u,z_i)\) exceeds that number. The closed convex upward set
\[
\left\{y:\exists u,\ y_i\ge f(u,z_i)\ \forall i\right\}
\]
does not contain the corresponding constant vector. A separating functional has nonnegative coordinates because the set is upward closed. Normalize those coordinates to sum to one. The convex combination of the \(z_i\) supplied by these weights proves the reverse minimax inequality. The forward inequality is immediate.

Finally, the expression maximized over \(z\) is positively homogeneous. Every nonzero \(z\in\mathcal Z_{\mathcal K}\) is a scalar multiple, with multiplier in \((0,1]\), of a member of \(\mathcal S_{\mathcal K}\). The zero vector supplies value zero. Consequently the maximum is precisely \([d_{\mathcal K}(r)]_+\). \(\square\)

The function \(d_{\mathcal K}\) is continuous, convex, and nonincreasing, since it is the maximum of affine functions with nonpositive slopes.

---

# Part X. The posterior and PEP interface

## 25. Finite entropy concentration is not itself a response-radius certificate

Let \(p_h\) be the posterior of a finite nuisance, and let
\[
\widehat g(h)\in\arg\max_g p_h(g).
\]

Since
\[
H(p_h)
=
\sum_g p_h(g)(-\ln p_h(g))
\ge-\ln\max_g p_h(g),
\]
we have
\[
\Pr\{g\ne\widehat g(h)\mid h\}
\le1-e^{-H(p_h)}.
\]

Averaging and using Jensen's inequality,
\[
\boxed{
\Pr\{g\ne\widehat g(\mathscr H)\}
\le1-e^{-H(g\mid\mathscr H)}.
}
\tag{92}
\]

Hence the sufficient condition
\[
H(g\mid\mathscr H)\le-\ln(1-\delta_{\mathrm{err}})
\tag{93}
\]
ensures MAP nuisance recovery with error at most \(\delta_{\mathrm{err}}\).

This is a useful certificate if nuisance identification is sufficient to identify the compatible response model. Otherwise additional model uncertainty remains.

For \(U(1)\), choose the posterior mean direction \(\widehat g(h)=\arg m_h\), with an arbitrary choice when \(m_h=0\). Then
\[
\mathbb E[1-\cos(g-\widehat g(h))\mid h]
=1-|m_h|.
\]

For \(s\in(0,\pi]\),
\[
\boxed{
\Pr\{\operatorname{dist}_{S^1}(g,\widehat g(h))\ge s\mid h\}
\le
\frac{1-|m_h|}{1-\cos s}.
}
\tag{94}
\]

This follows from Markov's inequality.

If the dispersion bound is only an average one, the corresponding unconditional version follows by averaging (94).

To turn angular concentration into a response-width bound, an angular regularity condition is necessary. For example,
\[
\sup_{\|u\|_W\le r}
\|\widehat D^{-1}(F_g(u)-F_{g'}(u))\|_2
\le L_{\mathrm{ang}}(r)
\operatorname{dist}_{S^1}(g,g').
\tag{95}
\]

The \(C^{1,1}\) condition in the edit variable \(u\) does not imply (95).

---

## 26. Correct simultaneous PEP radius

Fix a transcript \(h\). Suppose PEP supplies coordinatewise intervals
\[
l_{\mathrm{PEP},e}(u)
\le F_e(u)
\le h_{\mathrm{PEP},e}(u)
\]
simultaneously for all coordinates and all admissible edits, on a model-coverage event of probability at least \(1-\delta_{\mathrm{err}}\).

Define
\[
c_{\mathrm{PEP},e}(u)
=
\frac{h_{\mathrm{PEP},e}(u)+l_{\mathrm{PEP},e}(u)}2,
\]
\[
w_{\mathrm{PEP},e}(u)
=
\frac{h_{\mathrm{PEP},e}(u)-l_{\mathrm{PEP},e}(u)}2.
\]

Let the nominal unwhitened prediction be
\[
F_{\mathrm{nom}}(u)=F(0)+\widehat D Au.
\]

The correct single-origin error-radius upper bound is
\[
\boxed{
\begin{aligned}
\gamma_{\mathrm{PEP}}(r)
:=
\max_{\|u\|_W\le r}
\left[
\sum_e
\left(
\frac{
w_{\mathrm{PEP},e}(u)
+
|c_{\mathrm{PEP},e}(u)-F_{\mathrm{nom},e}(u)|
}{\widehat D_{ee}}
\right)^2
\right]^{1/2}.
\end{aligned}
}
\tag{96}
\]

Indeed,
\[
|F_e(u)-F_{\mathrm{nom},e}(u)|
\le
w_{\mathrm{PEP},e}(u)
+
|c_{\mathrm{PEP},e}(u)-F_{\mathrm{nom},e}(u)|.
\]

Therefore
\[
\|e_F(u)\|_2\le\gamma_{\mathrm{PEP}}(\|u\|_W).
\]

The capsule's proposed
\[
g_{\mathrm{eff}}(r)
=
\max_{\|u\|_W\le r}
\sqrt{\sum_e
\left(w_{\mathrm{PEP},e}(u)/\widehat D_{ee}\right)^2}
\]
is valid without correction only if the interval centers coincide with the chosen nominal affine prediction, or if a separate argument controls the center displacement.

If both the Taylor radius \(g\) and the PEP radius are valid, the strongest direct pointwise radius is their minimum, not their maximum:
\[
\|e_F(u)\|_2
\le
\min\{g(\|u\|_W),\gamma_{\mathrm{PEP}}(\|u\|_W)\}.
\tag{97}
\]

This minimum need not be convex as a function of the radius, a fact relevant to the fixed-point theorem below.

### Exact coordinate-box certificate

For a given \(u\), the largest possible conic loss over the rectangular PEP box is
\[
\boxed{
\begin{aligned}
B_{\mathrm{PEP}}(u)^2
={}&
\sum_{e\in E_{\mathrm{obj}}}
\frac{
\bigl(
|b_{\mathrm{tgt},e}-c_{\mathrm{PEP},e}(u)|
+w_{\mathrm{PEP},e}(u)
\bigr)^2
}{t_e^2}\\
&+
\sum_{e\in E_{\mathrm{prot}}}
\frac{
[-\tau_{\mathrm{reg}}-l_{\mathrm{PEP},e}(u)]_+^2
}{(t_e^{\mathrm p})^2}.
\end{aligned}
}
\tag{98}
\]

The proof is coordinatewise maximization of (22): each objective coordinate is moved to the farther interval endpoint, and each protected coordinate to the lower endpoint.

Thus
\[
v_+\le\min_{\|u\|_W\le R}B_{\mathrm{PEP}}(u).
\tag{99}
\]

Equality holds if the rectangular uncertainty set is genuinely realizable at every fixed \(u\). If PEP intervals are correlated across coordinates, (99) remains a valid upper bound.

For hard safety, one must additionally impose
\[
l_{\mathrm{PEP},e}(u)\ge-\tau_{\mathrm{reg}}
\qquad(e\in E_{\mathrm{prot}}).
\tag{100}
\]

This is often the strongest practically useful certificate, and it avoids reducing anisotropic uncertainty to a scalar radius.

---

# Part XI. OBS-1 — Deterministic fixed-point closure

## 27. The single-origin uncertainty problem

Assume the compatible models satisfy
\[
\|e_F(u)\|_2\le\gamma(\|u\|_W)
\qquad
(\|u\|_W\le R),
\tag{101}
\]
where \(\gamma:[0,R]\to\mathbb R_{\ge0}\) is continuous and nondecreasing.

Define
\[
\boxed{
v_{*,\mathrm{up}}(\gamma)
:=
\left[
\min_{0\le r\le R}
\{\gamma(r)+d_{\mathcal K}(r)\}
\right]_+.
}
\tag{102}
\]

Define the restricted convex conjugate
\[
\gamma_R^*(a)=
\max_{0\le r\le R}\{ar-\gamma(r)\}.
\tag{103}
\]

The corresponding pure-dual quantity is
\[
\boxed{
v_{*,\mathrm{low}}(\gamma)
:=
\left[
\max_{z\in\mathcal S_{\mathcal K}}
\{\alpha_z-\gamma_R^*(a_z)\}
\right]_+.
}
\tag{104}
\]

Finally define the common-edit scalar bound
\[
\boxed{
V_{\mathrm{common}}(\gamma)
:=
\min_{0\le r\le R}
\{\gamma(r)+[d_{\mathcal K}(r)]_+\}.
}
\tag{105}
\]

Elementary minimax inequalities give
\[
v_{*,\mathrm{low}}(\gamma)
\le v_{*,\mathrm{up}}(\gamma)
\le V_{\mathrm{common}}(\gamma).
\tag{106}
\]

At this point, however, the names “low” and “up” describe the two geometric optimization expressions. Their relationship to a particular restricted \(\mathcal V_{\mathrm{compat}}\) still needs proof.

---

## 28. Fixed-point selection lemma

### Lemma 12 — Frozen-error best-response fixed point

Let \(B\) be a nonempty compact convex ball in a finite-dimensional normed space. Let
\[
Q:B\times B\to\mathbb R
\]
be continuous, and suppose \(v\mapsto Q(u,v)\) is convex for every fixed \(u\).

Then there exists \(u_*\in B\) such that
\[
\boxed{
Q(u_*,u_*)=\min_{v\in B}Q(u_*,v).
}
\tag{107}
\]

### Proof

For \(\epsilon>0\), define
\[
T_\epsilon(u)
=
\arg\min_{v\in B}
\{Q(u,v)+\epsilon\|v\|_W^2\}.
\]

The objective is continuous and strictly convex in \(v\), hence the minimizer exists and is unique.

The map \(T_\epsilon\) is continuous. Indeed, if \(u_n\to u\), compactness supplies a convergent subsequence of \(T_\epsilon(u_n)\). Passing to the limit in the defining optimality inequality shows that the subsequential limit minimizes the objective at \(u\). Uniqueness makes it \(T_\epsilon(u)\). Thus every convergent subsequence has the same limit, proving continuity.

By the finite-dimensional Brouwer fixed-point theorem, \(T_\epsilon\) has a fixed point \(u_\epsilon\).

For clarity, the fixed-point principle used here follows from the usual Sperner argument: map a containing simplex continuously into itself by composing the self-map of the ball with radial retraction onto the ball. Triangulate the simplex with mesh tending to zero. At a nonfixed vertex, label it by a barycentric coordinate that exceeds the corresponding coordinate of its image. Missing-face labels are forbidden, so Sperner's lemma supplies a fully labeled simplex. The parity proof of Sperner's lemma counts facets carrying labels \(0,\ldots,n-1\): interior facets occur twice, and induction on the boundary gives an odd number of such boundary facets, forcing a fully labeled simplex. A convergent sequence of shrinking fully labeled simplices gives a point whose every barycentric coordinate is at least that of its image. Since both coordinate sums equal one, all coordinates agree. The fixed point lies in the ball because the image does.

At \(u_\epsilon\),
\[
Q(u_\epsilon,u_\epsilon)+\epsilon\|u_\epsilon\|_W^2
\le Q(u_\epsilon,v)+\epsilon\|v\|_W^2
\]
for every \(v\in B\).

Choose a sequence \(\epsilon_n\downarrow0\) with \(u_{\epsilon_n}\to u_*\), using compactness. Passing to the limit yields
\[
Q(u_*,u_*)\le Q(u_*,v)
\]
for every \(v\in B\), proving (107). \(\square\)

---

## 29. General signed-radius upper certificate

### Theorem 13

For any family of continuous response errors satisfying (101),
\[
\boxed{
v_*\le v_{*,\mathrm{up}}(\gamma).
}
\tag{108}
\]

Also,
\[
\boxed{
v_+\le V_{\mathrm{common}}(\gamma).
}
\tag{109}
\]

No convexity of \(\gamma\) is required for these two conclusions.

### Proof of (108)

Fix a compatible model \(F\) and a radius \(r\in[0,R]\).

Apply Lemma 12 on \(B_r=\{u:\|u\|_W\le r\}\) with
\[
Q(u,v)=p(x-Av-e_F(u)).
\]

This function is continuous, and it is convex in \(v\).

There exists \(u_*\in B_r\) for which
\[
p(x-Au_*-e_F(u_*))
=
\min_{v\in B_r}p(x-Av-e_F(u_*)).
\]

Apply the nominal projection formula (91) to the shifted target \(x-e_F(u_*)\). We obtain
\[
\begin{aligned}
p(x-Au_*-e_F(u_*))
&=
\left[
\max_{z\in\mathcal S_{\mathcal K}}
\{
\alpha_z-\langle z,e_F(u_*)\rangle-ra_z
\}
\right]_+\\
&\le
[d_{\mathcal K}(r)+\|e_F(u_*)\|_2]_+\\
&\le
[d_{\mathcal K}(r)+\gamma(r)]_+.
\end{aligned}
\]

Thus
\[
\min_{\|u\|_W\le R}\ell_F^{\mathcal K}(u;b_{\mathrm{tgt}})
\le
[d_{\mathcal K}(r)+\gamma(r)]_+.
\]

Minimize over \(r\) and then take the supremum over compatible \(F\). This proves (108).

### Proof of (109)

Choose \(u_r\in B_r\) attaining the nominal distance in (91). The distance function is 1-Lipschitz, so
\[
\begin{aligned}
\ell_F^{\mathcal K}(u_r;b_{\mathrm{tgt}})
&=p(x-Au_r-e_F(u_r))\\
&\le p(x-Au_r)+\|e_F(u_r)\|_2\\
&\le[d_{\mathcal K}(r)]_++\gamma(r).
\end{aligned}
\]

The same \(u_r\) works for every compatible \(F\). Minimizing over \(r\) proves (109). \(\square\)

### Consequence

The condition
\[
\min_r\{\gamma(r)+d_{\mathcal K}(r)\}
\le\tau_{\mathrm{M01}}
\tag{110}
\]
already implies
\[
v_*\le\tau_{\mathrm{M01}}
\]
for \(\tau_{\mathrm{M01}}\ge0\), even when the minimizing radius has negative signed distance.

The additional condition \(d_{\mathcal K}(r^*)\ge0\) is needed to identify the same scalar expression with the **common-edit upper certificate** (105), not to prove the model-adaptive upper inequality (108).

---

## 30. Stronger deterministic closure for convex radii

The next result is the main deterministic improvement.

### Theorem 14 — Fixed-point pure-dual upper bound

Under (101), suppose additionally that \(\gamma\) is convex and nondecreasing.

Then
\[
\boxed{
v_*
\le
v_{*,\mathrm{low}}(\gamma).
}
\tag{111}
\]

In particular, the apparent kink gap between the scalar pure-dual and radial minimax expressions is not itself an obstruction to proving the sharper deterministic upper bound.

### Proof

Fix \(F\), and abbreviate
\[
e=e_F.
\]

If some edit \(u\in B_R\) satisfies
\[
p(x-Au-e(u))=0,
\]
then the result is immediate.

Otherwise,
\[
p(x-Au-e(u))>0
\qquad\text{for every }u\in B_R.
\tag{112}
\]

Consider the continuous frozen-error objective
\[
Q(u,v)=p(x-Av-e(u))+\gamma(\|v\|_W).
\tag{113}
\]

Because \(p\) is convex and \(\gamma\) is convex and nondecreasing, \(v\mapsto Q(u,v)\) is convex.

By Lemma 12, there is a fixed-point minimizer \(u_*\in B_R\):
\[
u_*\in
\arg\min_{v\in B_R}
\left\{
p(x-Av-e(u_*))+\gamma(\|v\|_W)
\right\}.
\tag{114}
\]

Write
\[
y_*=x-Au_*-e(u_*).
\]

By (112), \(p(y_*)>0\). At such a point the distance is differentiable, with
\[
z_*:=\nabla p(y_*)
=
\frac{
\bigl((y_*)_{\mathrm{obj}},[(y_*)_{\mathrm{prot}}]_+\bigr)
}{p(y_*)}.
\]

Hence
\[
z_*\in\mathcal S_{\mathcal K},
\qquad
p(y_*)=\langle z_*,y_*\rangle.
\tag{115}
\]

We now prove the crucial linearized optimality statement:
\[
u_*\in
\arg\min_{v\in B_R}
\left\{
-\langle z_*,Av\rangle+\gamma(\|v\|_W)
\right\}.
\tag{116}
\]

Fix \(v\in B_R\), and put
\[
v_t=(1-t)u_*+tv,\qquad t\in(0,1].
\]

By (114),
\[
0\le
p(y_*-tA(v-u_*))-p(y_*)
+\gamma(\|v_t\|_W)-\gamma(\|u_*\|_W).
\]

Convexity of the radial function gives
\[
\gamma(\|v_t\|_W)-\gamma(\|u_*\|_W)
\le
t\bigl(\gamma(\|v\|_W)-\gamma(\|u_*\|_W)\bigr).
\]

Divide by \(t\) and let \(t\downarrow0\). Differentiability of \(p\) at \(y_*\) gives
\[
0\le
-\langle z_*,A(v-u_*)\rangle+
\gamma(\|v\|_W)-\gamma(\|u_*\|_W).
\]

This is exactly (116).

Using (115), the error-radius bound, and (116), we obtain
\[
\begin{aligned}
\ell_F^{\mathcal K}(u_*;b_{\mathrm{tgt}})
&=\langle z_*,x-Au_*-e(u_*)\rangle\\
&\le
\langle z_*,x-Au_*\rangle+\gamma(\|u_*\|_W)\\
&=
\min_{v\in B_R}
\{\langle z_*,x-Av\rangle+\gamma(\|v\|_W)\}\\
&=
\min_{0\le r\le R}
\{\alpha_{z_*}-ra_{z_*}+\gamma(r)\}\\
&=
\alpha_{z_*}-\gamma_R^*(a_{z_*})\\
&\le
\max_{z\in\mathcal S_{\mathcal K}}
\{\alpha_z-\gamma_R^*(a_z)\}.
\end{aligned}
\]

The radial minimization equality follows because the maximum of \(\langle A^{\mathsf T}z_*,v\rangle\) on a \(W\)-sphere of radius \(r\) is \(ra_{z_*}\).

We have proved the desired upper bound for every \(F\). Taking the supremum proves (111). \(\square\)

### Why this avoids the illegal minimax interchange

The unit dual section \(\mathcal S_{\mathcal K}\) is nonconvex. One cannot simply assert
\[
\max_{z\in\mathcal S_{\mathcal K}}\min_r f(z,r)
=
\min_r\max_{z\in\mathcal S_{\mathcal K}}f(z,r).
\]

Theorem 14 does not make that assertion.

Instead, it constructs a model-dependent edit through a convex frozen-error best-response problem. At its fixed point, the actual conic projection selects the correct pure dual direction.

This is the mechanism that avoids the cone-face switching obstruction in the deterministic \(v_*\) upper bound.

---

## 31. Exact deterministic \(C^{1,1}\) minimax equality

Now impose the full isotropic single-origin model class
\[
\mathcal V_{\mathrm{iso}}
=
\left\{
F:
\begin{array}{l}
e_F(0)=0,\\
\|De_F(0)\|_{W\to2}\le\eta_{\mathrm{jac}},\\
\operatorname{Lip}_{W\to2}(De_F)\le L_{\mathrm{lip}}
\end{array}
\right\},
\tag{117}
\]
with \(e_F\) defined in (87).

Let
\[
g(r)=\eta_{\mathrm{jac}}r+\frac{L_{\mathrm{lip}}}{2}r^2.
\]

This class is assumed to contain all maps satisfying the stated constraints, without additional coordinate coupling, calibration conditions, or symmetry restrictions that exclude the extremizers constructed below.

### Theorem 15 — Exact deterministic closure

For the full isotropic class (117),
\[
\boxed{
v_*
=
v_{*,\mathrm{low}}(g)
=
\left[
\max_{z\in\mathcal S_{\mathcal K}}
\{
\alpha_z-g_R^*(a_z)
\}
\right]_+.
}
\tag{118}
\]

Furthermore,
\[
\boxed{
v_+
=
V_{\mathrm{common}}(g)
=
\min_{0\le r\le R}
\{g(r)+[d_{\mathcal K}(r)]_+\}.
}
\tag{119}
\]

The optimistic value is
\[
\boxed{
v_-=
\min_{\|u\|_W\le R}
[p(x-Au)-g(\|u\|_W)]_+.
}
\tag{120}
\]

### Proof of (118)

The Taylor remainder bound gives
\[
\|e_F(u)\|_2\le g(\|u\|_W)
\]
for every \(F\in\mathcal V_{\mathrm{iso}}\).

Theorem 14 therefore gives
\[
v_*\le v_{*,\mathrm{low}}(g).
\tag{121}
\]

For the reverse inequality, fix \(z\in\mathcal S_{\mathcal K}\), and abbreviate
\[
a=a_z,\qquad b=A^{\mathsf T}z.
\]

Choose the covector
\[
p_z=
\begin{cases}
\displaystyle
\frac{\min\{\eta_{\mathrm{jac}},a\}}{a}b,
&a>0,\\[2mm]
0,&a=0.
\end{cases}
\]

Then
\[
\|p_z\|_{W^{-1}}\le\eta_{\mathrm{jac}},
\qquad
\|b-p_z\|_{W^{-1}}=[a-\eta_{\mathrm{jac}}]_+.
\]

Construct the compatible error
\[
\boxed{
e_z(u)=
-z\left(
\langle p_z,u\rangle+
\frac{L_{\mathrm{lip}}}{2}\|u\|_W^2
\right).
}
\tag{122}
\]

Since \(\|z\|_2=1\),
\[
\|De_z(0)\|_{W\to2}
=\|p_z\|_{W^{-1}}
\le\eta_{\mathrm{jac}}.
\]

Moreover,
\[
De_z(u)-De_z(v)
=
-L_{\mathrm{lip}}z(W(u-v))^{\mathsf T},
\]
so
\[
\|De_z(u)-De_z(v)\|_{W\to2}
=
L_{\mathrm{lip}}\|u-v\|_W.
\]

Thus \(e_z\) belongs to the full class.

For every edit,
\[
\begin{aligned}
p(x-Au-e_z(u))
&\ge
\langle z,x-Au-e_z(u)\rangle\\
&=
\alpha_z-\langle b-p_z,u\rangle
+\frac{L_{\mathrm{lip}}}{2}\|u\|_W^2.
\end{aligned}
\]

Consequently,
\[
\begin{aligned}
\min_{\|u\|_W\le R}p(x-Au-e_z(u))
&\ge
\left[
\alpha_z+
\min_{0\le r\le R}
\left\{
-[a-\eta_{\mathrm{jac}}]_+r
+\frac{L_{\mathrm{lip}}}{2}r^2
\right\}
\right]_+\\
&=
[\alpha_z-g_R^*(a_z)]_+.
\end{aligned}
\]

For \(a\le\eta_{\mathrm{jac}}\), both scalar minima are zero; for \(a>\eta_{\mathrm{jac}}\), the scalar objectives coincide.

Taking the supremum over \(z\) gives
\[
v_*\ge v_{*,\mathrm{low}}(g).
\]

Together with (121), this proves (118).

### Proof of (119)

For a fixed edit \(u\) with \(r=\|u\|_W\), the set of pointwise errors attainable by the class (117) is the entire Euclidean ball of radius \(g(r)\).

To see this, suppose \(r>0\). For a unit output vector \(w\), let
\[
q=\eta_{\mathrm{jac}}\frac{Wu}{r}.
\]

Then \(\|q\|_{W^{-1}}=\eta_{\mathrm{jac}}\), and the function
\[
e(v)=w\left(
\langle q,v\rangle+
\frac{L_{\mathrm{lip}}}{2}\|v\|_W^2
\right)
\]
belongs to the class and satisfies \(e(u)=g(r)w\). Scaling this function by any number in \([0,1]\) produces every point in the ball. The case \(r=0\) is immediate.

Therefore
\[
\sup_{F\in\mathcal V_{\mathrm{iso}}}
p(x-Au-e_F(u))
=p(x-Au)+g(\|u\|_W).
\tag{123}
\]

The upper inequality follows from the 1-Lipschitz property of \(p\).

For equality, if \(p(x-Au)>0\), choose the error opposite to the unit conic residual direction. If \(p(x-Au)=0\), choose an arbitrary objective unit direction; this is possible because \(m_{\mathrm{obj}}\ge1\). In either case the increase is precisely \(g(r)\).

It remains to minimize (123). For any \(u\) of norm \(r\),
\[
g(r)+p(x-Au)\ge g(r)+[d_{\mathcal K}(r)]_+.
\]

Conversely, for each \(r\), a minimizer of the nominal radial distance has norm at most \(r\). Monotonicity of \(g\) gives the reverse inequality after taking the minimum over \(r\). This proves (119).

### Proof of (120)

For fixed \(u\), the smallest possible distance obtained by moving \(x-Au\) by a vector from the ball of radius \(g(\|u\|_W)\) is
\[
[p(x-Au)-g(\|u\|_W)]_+.
\]

The lower bound follows from the triangle inequality, and equality follows by moving toward the Euclidean projection onto \(\mathcal C_0\).

The pointwise ball realizability established above permits that error to be generated by a compatible model. Taking the minimum over \(u\) proves (120). \(\square\)

### Closed form of the conjugate

If \(L_{\mathrm{lip}}>0\), define
\[
r_a=
\operatorname{clip}\left(
\frac{a-\eta_{\mathrm{jac}}}{L_{\mathrm{lip}}},
0,R
\right).
\]

Then
\[
\boxed{
g_R^*(a)
=
(a-\eta_{\mathrm{jac}})r_a
-\frac{L_{\mathrm{lip}}}{2}r_a^2.
}
\tag{124}
\]

If \(L_{\mathrm{lip}}=0\), then
\[
g_R^*(a)=R[a-\eta_{\mathrm{jac}}]_+.
\tag{125}
\]

Thus the exact deterministic value (118) reduces to a finite-dimensional optimization over the unit dual section.

---

# Part XII. OBS-1 — Track 1A-type kink-gap identity and bound

## 32. Exact gap formula

Retain the full isotropic class.

Define
\[
f_z(r)=g(r)+\alpha_z-ra_z.
\]

Put
\[
m=
\min_{0\le r\le R}\max_{z\in\mathcal S_{\mathcal K}}f_z(r)
=
\min_r\{g(r)+d_{\mathcal K}(r)\}
\]
and
\[
M=
\max_{z\in\mathcal S_{\mathcal K}}\min_{0\le r\le R}f_z(r).
\]

Thus
\[
v_{*,\mathrm{up}}=[m]_+,
\qquad
v_*=v_{*,\mathrm{low}}=[M]_+.
\]

Let \(r^*\) minimize \(g+d_{\mathcal K}\), and define the active set
\[
\mathcal A(r^*)=
\left\{
z\in\mathcal S_{\mathcal K}:
\alpha_z-r^*a_z=d_{\mathcal K}(r^*)
\right\}.
\]

For any \(z\), define the face slack
\[
S_z(r^*)
=
d_{\mathcal K}(r^*)-\alpha_z+r^*a_z\ge0
\]
and the radial Fenchel gap
\[
\Gamma_z(r^*)
=
g(r^*)-r^*a_z+g_R^*(a_z)\ge0.
\]

### Theorem 16 — Exact kink gap

Define
\[
\Delta_{\mathrm{kink}}
:=
v_{*,\mathrm{up}}-v_{*,\mathrm{low}}.
\]

Then
\[
\boxed{
\Delta_{\mathrm{kink}}
=
\min\left\{
v_{*,\mathrm{up}},
\min_{z\in\mathcal S_{\mathcal K}}
\bigl(S_z(r^*)+\Gamma_z(r^*)\bigr)
\right\}.
}
\tag{126}
\]

In particular,
\[
\boxed{
0\le\Delta_{\mathrm{kink}}
\le
\min\left\{
v_{*,\mathrm{up}},
\min_{z\in\mathcal A(r^*)}\Gamma_z(r^*)
\right\}.
}
\tag{127}
\]

### Proof

For each \(z\),
\[
\begin{aligned}
m-(\alpha_z-g_R^*(a_z))
&=
g(r^*)+d_{\mathcal K}(r^*)-\alpha_z+g_R^*(a_z)\\
&=
S_z(r^*)+\Gamma_z(r^*).
\end{aligned}
\]

Taking the minimum over \(z\) gives
\[
m-M=\min_z(S_z+\Gamma_z).
\]

Because \(M\le m\),
\[
[m]_+-[M]_+
=
\min\{[m]_+,m-M\}.
\]

This proves (126).

For active \(z\), \(S_z=0\), giving (127). \(\square\)

---

## 33. Explicit quadratic kink-gap estimate

Assume \(L_{\mathrm{lip}}>0\), and suppose \(r^*\in(0,R)\).

Define
\[
a_-:=\min_{z\in\mathcal A(r^*)}a_z,
\qquad
a_+:=\max_{z\in\mathcal A(r^*)}a_z.
\]

Since \(d_{\mathcal K}\) is a maximum of affine functions,
\[
d_{\mathcal K,-}'(r^*)=-a_+,
\qquad
d_{\mathcal K,+}'(r^*)=-a_-.
\]

Optimality of \(r^*\) therefore implies
\[
a_-\le g'(r^*)\le a_+.
\tag{128}
\]

Writing
\[
s^*:=g'(r^*)
=\eta_{\mathrm{jac}}+L_{\mathrm{lip}}r^*,
\]
the quadratic conjugate satisfies
\[
\Gamma_z(r^*)
\le
\frac{(a_z-s^*)^2}{2L_{\mathrm{lip}}}.
\tag{129}
\]

This follows by replacing the restricted conjugate by its unrestricted quadratic conjugate; restriction can only decrease the maximum.

Choose whichever active endpoint \(a_-\) or \(a_+\) is closest to \(s^*\). By (128),
\[
\min\{|s^*-a_-|,|a_+-s^*|\}
\le\frac{a_+-a_-}{2}.
\]

Hence
\[
\boxed{
\Delta_{\mathrm{kink}}
\le
\min\left\{
v_{*,\mathrm{up}},
\frac{
\min\{(s^*-a_-)^2,(a_+-s^*)^2\}
}{2L_{\mathrm{lip}}}
\right\}
}
\tag{130}
\]
and therefore
\[
\boxed{
\Delta_{\mathrm{kink}}
\le
\min\left\{
v_{*,\mathrm{up}},
\frac{(a_+-a_-)^2}{8L_{\mathrm{lip}}}
\right\}.
}
\tag{131}
\]

For \(L_{\mathrm{lip}}=0\), use the exact expression
\[
\Gamma_z(r^*)
=
r^*[\eta_{\mathrm{jac}}-a_z]_+
+
(R-r^*)[a_z-\eta_{\mathrm{jac}}]_+.
\tag{132}
\]

The zero-curvature case must not be handled by dividing by \(L_{\mathrm{lip}}\).

---

## 34. Exact equality condition outside the interior kink

### Theorem 17

Let \(r^*\) minimize \(g+d_{\mathcal K}\).

If any one of the following holds, then
\[
v_{*,\mathrm{low}}=v_{*,\mathrm{up}}:
\]

1. \(v_{*,\mathrm{up}}=0\);
2. \(r^*\in\{0,R\}\);
3. \(d_{\mathcal K}(r^*)\ge0\);
4. there exists an active direction \(z_*\in\mathcal A(r^*)\) for which \(r^*\) minimizes \(f_{z_*}\).

For an interior minimizer with \(L_{\mathrm{lip}}>0\), condition 4 is equivalent to the existence of an active \(z_*\) satisfying
\[
a_{z_*}=g'(r^*).
\tag{133}
\]

When \(v_{*,\mathrm{up}}>0\), condition 4 is also necessary for equality.

### Proof

Condition 1 is immediate from (106).

Condition 4 gives \(S_{z_*}=\Gamma_{z_*}=0\), so equality follows from (126).

Conversely, when \(v_{*,\mathrm{up}}>0\), equality in (126) requires some \(z_*\) with
\[
S_{z_*}+\Gamma_{z_*}=0.
\]
Both terms are nonnegative, so both vanish. This is exactly condition 4.

If \(r^*=0\), one-sided optimality gives
\[
g'_+(0)\ge a_-.
\]
Choose an active direction with slope parameter \(a_-\). Its convex scalar objective is minimized at zero.

If \(r^*=R\), one-sided optimality gives
\[
g'_-(R)\le a_+.
\]
Choose an active direction with slope parameter \(a_+\). Its scalar objective is minimized at \(R\).

Now suppose \(r^*\in(0,R)\) and
\[
d_{\mathcal K}(r^*)>0.
\]

The function
\[
z\mapsto\langle z,x\rangle-r^*\|A^{\mathsf T}z\|_{W^{-1}}
\]
is concave and positively homogeneous on the dual cone.

If two distinct unit directions were active, their midpoint would have norm strictly less than one and value at least \(d_{\mathcal K}(r^*)>0\). Normalizing that midpoint to unit norm would strictly increase the value, contradicting maximality.

Hence the active direction is unique. By (128), its slope parameter must equal \(g'(r^*)\), proving condition 4.

Finally suppose
\[
d_{\mathcal K}(r^*)=0.
\]

The set of nonzero maximizing vectors on the dual cone is closed under positive linear combinations except for combinations that vanish: concavity gives value at least zero, and homogeneity together with maximality on the unit section gives value at most zero.

Choose active directions \(z_-,z_+\) attaining \(a_-,a_+\).

If \(a_-=a_+\), (128) already gives the desired slope.

Otherwise, \(z_-\) and \(z_+\) cannot be antipodal, since the norm defining \(a_z\) is unchanged by negation. Therefore the path
\[
z(t)=
\frac{(1-t)z_-+tz_+}
{\|(1-t)z_-+tz_+\|_2},
\qquad 0\le t\le1,
\]
is well-defined, continuous, and consists entirely of active unit directions.

The continuous function \(t\mapsto a_{z(t)}\) takes the endpoint values \(a_-\) and \(a_+\). By the intermediate value theorem and (128), it attains \(g'(r^*)\).

This establishes condition 4 in the remaining case. \(\square\)

### Exact OBS-1 diagnosis

A positive deterministic radial kink gap requires all of:

\[
\boxed{
\begin{gathered}
0<r^*<R,\\
d_{\mathcal K}(r^*)<0,\\
g(r^*)+d_{\mathcal K}(r^*)>0,\\
g'(r^*)\notin
\{a_z:z\in\mathcal A(r^*)\}.
\end{gathered}
}
\tag{134}
\]

The first three conditions alone do not imply a positive gap. The missing condition is the absence of a pure active direction with the correct slope.

---

# Part XIII. EXPLICIT_COUNTEREXAMPLE — Rational interior cone kink witness

The capsule mentions a 3D numerical witness of gap \(0.002414\), but does not provide its coordinates. The following independent rational witness establishes the phenomenon exactly.

Use
\[
m_{\mathrm{obj}}=m_{\mathrm{prot}}=1,
\qquad
\widehat D=I_2,
\]
\[
A=I_2,\qquad
x=(4,0),
\qquad
R=2,
\]
\[
\eta_{\mathrm{jac}}=0,
\qquad
L_{\mathrm{lip}}=\frac{326}{75}.
\]

Set
\[
W^{-1}=
\begin{pmatrix}
25&4/5\\
4/5&14/5
\end{pmatrix}.
\tag{135}
\]

This matrix is positive definite because its determinant is
\[
25\cdot\frac{14}{5}-\frac{16}{25}
=\frac{1734}{25}>0.
\]

The uncertainty radius is
\[
g(r)=\frac{163}{75}r^2.
\]

Write a dual unit direction as
\[
z=(x_1,x_2),\qquad x_1^2+x_2^2=1,\quad x_2\ge0.
\]

Then
\[
\alpha_z=4x_1,
\]
\[
a_z^2=
25x_1^2+\frac85x_1x_2+\frac{14}{5}x_2^2.
\]

At radius \(r=1\), the following exact factorization holds:
\[
\boxed{
a_z^2-(1+4x_1)^2
=
\left(1-\frac{3x_1+4x_2}{5}\right)
\left(5(1-x_1)+4x_2\right).
}
\tag{136}
\]

Both factors are nonnegative:

- the first by Cauchy–Schwarz and \(\|(3/5,4/5)\|_2=1\);
- the second by \(x_1\le1\) and \(x_2\ge0\).

Therefore
\[
a_z\ge1+4x_1
\]
whenever \(1+4x_1\ge0\), and the same inequality is automatic otherwise.

It follows that
\[
4x_1-a_z\le-1.
\]

Equality holds precisely at
\[
z_1=(1,0),
\qquad
z_2=(3/5,4/5).
\]

Their slope parameters are
\[
a_{z_1}=5,
\qquad
a_{z_2}=\frac{17}{5}.
\]

Thus
\[
d_{\mathcal K}(1)=-1.
\]

Moreover,
\[
\frac{17}{5}
<
g'(1)=\frac{326}{75}
<
5.
\]

Hence \(r^*=1\) minimizes the convex function \(g+d_{\mathcal K}\), and
\[
\boxed{
v_{*,\mathrm{up}}
=
g(1)+d_{\mathcal K}(1)
=
\frac{88}{75}.
}
\tag{137}
\]

Neither active direction has slope parameter \(326/75\), so there is a strict pure-dual gap.

To calculate its exact size, observe that the unconstrained radial minimizer \(a_z/L_{\mathrm{lip}}\) lies below \(R=2\) for every unit \(z\). Indeed,
\[
a_z^2\le\operatorname{tr}(W^{-1})=\frac{139}{5}.
\]

Thus
\[
g_R^*(a_z)=\frac{a_z^2}{2L_{\mathrm{lip}}}.
\]

For \(x_1\in[0,1]\), put \(x_2=\sqrt{1-x_1^2}\). The pure-dual objective becomes
\[
P(x_1)
=
4x_1-
\frac{
\frac{14}{5}
+\frac{111}{5}x_1^2
+\frac85x_1\sqrt{1-x_1^2}
}{
2L_{\mathrm{lip}}
}.
\]

For \(x_1<0\), the objective is nonpositive. On \((0,1)\),
\[
P'(x_1)
=
4-
\frac{
\frac{111}{5}x_1+
\frac45\frac{1-2x_1^2}{\sqrt{1-x_1^2}}
}{
L_{\mathrm{lip}}
}.
\]

Direct substitution gives
\[
P'(4/5)=0.
\]

Further,
\[
P''(x_1)
=
-\frac1{L_{\mathrm{lip}}}
\left[
\frac{111}{5}
-\frac45
\frac{x_1(3-2x_1^2)}{(1-x_1^2)^{3/2}}
\right].
\]

The fraction in the brackets is strictly increasing, because
\[
\frac{d}{dx}
\frac{x(3-2x^2)}{(1-x^2)^{3/2}}
=
\frac{3}{(1-x^2)^{5/2}}>0.
\]

Hence \(P''\) changes sign at most once, and from negative to positive. Since \(P''(4/5)<0\), the only possible global maximum on \([0,1]\) is attained at \(4/5\) or an endpoint.

The relevant exact values are
\[
P(0)<0,
\]
\[
P(1)=\frac{733}{652},
\]
and
\[
P(4/5)=\frac{1883}{1630}.
\]

The last is the largest. Therefore Theorem 15 gives
\[
\boxed{
v_*=v_{*,\mathrm{low}}
=\frac{1883}{1630}.
}
\tag{138}
\]

The exact kink gap is
\[
\boxed{
\Delta_{\mathrm{kink}}
=
\frac{88}{75}-\frac{1883}{1630}
=
\frac{443}{24450}
\approx0.0181186094.
}
\tag{139}
\]

This is an exact rational instance of OBS-1, not a floating-point artifact.

A third edit coordinate can be added with zero nominal response and an independent positive-definite weight without changing these values.

### Python verification of the rational coordinates

```python
from fractions import Fraction as Q

L = Q(326, 75)
R = Q(2)

def a2(x, y):
    return 25*x*x + Q(8, 5)*x*y + Q(14, 5)*y*y

def pure_value(x, y):
    return 4*x - a2(x, y)/(2*L)

z1 = (Q(1), Q(0))
z2 = (Q(3, 5), Q(4, 5))
z0 = (Q(4, 5), Q(3, 5))

assert a2(*z1) == 25
assert a2(*z2) == Q(17, 5)**2
assert a2(*z0) == Q(2222, 125)

v_up = L/2 - 1
v_low = pure_value(*z0)
gap = v_up - v_low

assert v_up == Q(88, 75)
assert v_low == Q(1883, 1630)
assert gap == Q(443, 24450)
assert pure_value(*z1) == Q(733, 652)
assert pure_value(*z1) < v_low

print(v_up, float(v_up))
print(v_low, float(v_low))
print(gap, float(gap))
```

The derivative argument above establishes global optimality; the code checks the exact rational arithmetic.

---

# Part XIV. OBS-1 — Track 1B-type randomized mixture closure

There are two distinct randomized games. They must not be identified.

## 35. Randomized dual-direction closure

Let \(\mathcal P(\mathcal S_{\mathcal K})\) denote probability distributions on the unit dual section.

Define
\[
V_{\mathrm{dir,mix}}
:=
\left[
\sup_{\pi\in\mathcal P(\mathcal S_{\mathcal K})}
\min_{0\le r\le R}
\int f_z(r)\,d\pi(z)
\right]_+.
\tag{140}
\]

### Theorem 18 — Exact two-direction mixture closure

For continuous convex \(g\),
\[
\boxed{
V_{\mathrm{dir,mix}}=v_{*,\mathrm{up}}(g).
}
\tag{141}
\]

An optimal mixture can be chosen with support on at most two active dual directions.

### Proof

For every probability distribution \(\pi\),
\[
\min_r\int f_z(r)\,d\pi(z)
\le
\min_r\max_z f_z(r)=m.
\]

Conversely, let \(r^*\) minimize \(g+d_{\mathcal K}\).

If \(r^*\) is an endpoint, the one-sided derivative argument of Theorem 17 supplies a single active direction for which \(r^*\) minimizes \(f_z\).

Suppose \(r^*\) is interior. The subgradient optimality condition is
\[
0\in\partial g(r^*)+[-a_+,-a_-].
\]

Hence some
\[
s^*\in\partial g(r^*)\cap[a_-,a_+].
\]

Choose active directions \(z_-,z_+\) realizing \(a_-,a_+\). If \(a_-=a_+\), use either one. Otherwise choose \(p\in[0,1]\) satisfying
\[
p a_++(1-p)a_-=s^*.
\]

Set
\[
\pi=p\delta_{z_+}+(1-p)\delta_{z_-}.
\]

Since both directions are active,
\[
\int f_z(r^*)\,d\pi(z)=m.
\]

The expected scalar objective is
\[
r\mapsto
g(r)+
p\alpha_{z_+}+(1-p)\alpha_{z_-}
-rs^*.
\]

Its subgradient contains zero at \(r^*\). By convexity, \(r^*\) minimizes it. Therefore
\[
\min_r\int f_z(r)\,d\pi(z)=m.
\]

Combining both inequalities and taking positive parts proves (141). \(\square\)

For the rational witness (135),
\[
p=
\frac{326/75-17/5}{5-17/5}
=\frac{71}{120}
\]
on \(z_1=(1,0)\), and \(49/120\) on \(z_2=(3/5,4/5)\).

The mixture has precisely the missing slope:
\[
\frac{71}{120}\cdot5+
\frac{49}{120}\cdot\frac{17}{5}
=
\frac{326}{75}.
\]

It closes the exact gap of \(443/24450\) in the scalar dual-direction game.

---

## 36. Randomized mixtures of actual compatible models

Now consider the different game in which a compatible model is randomly selected but its identity is not revealed to the editor.

Define
\[
V_{\mathrm{model,mix}}
=
\sup_{\Pi\in\mathcal P(\mathcal V_{\mathrm{iso}})}
\min_{\|u\|_W\le R}
\mathbb E_{F\sim\Pi}\ell_F^{\mathcal K}(u;b_{\mathrm{tgt}}).
\tag{142}
\]

### Theorem 19 — Actual-model mixture closure

For the full isotropic class (117), with \(m_{\mathrm{obj}}\ge1\),
\[
\boxed{
V_{\mathrm{model,mix}}
=
v_+
=
\inf_{\nu\in\mathcal P(B_R)}
\sup_{F\in\mathcal V_{\mathrm{iso}}}
\mathbb E_{u\sim\nu}\ell_F^{\mathcal K}(u;b_{\mathrm{tgt}}).
}
\tag{143}
\]

In fact, a mixture of at most two compatible models suffices to attain the lower bound on the left.

### Proof

Using (119), (89), and convex minimax,
\[
\begin{aligned}
v_+
&=
\min_{\|u\|_W\le R}
\left\{
p(x-Au)+g(\|u\|_W)
\right\}\\
&=
\max_{z\in\mathcal Z_{\mathcal K}}
\left\{
\langle z,x\rangle-g_R^*(\|A^{\mathsf T}z\|_{W^{-1}})
\right\}.
\end{aligned}
\tag{144}
\]

Choose a maximizing \(z_0\in\mathcal Z_{\mathcal K}\).

Since \(m_{\mathrm{obj}}\ge1\), every point of \(\mathcal Z_{\mathcal K}\) is a convex combination of at most two members of \(\mathcal S_{\mathcal K}\). Indeed, keep the protected coordinates fixed and intersect a line in an objective-coordinate direction with the unit sphere.

Thus
\[
z_0=pz_1+(1-p)z_2
\]
for \(z_1,z_2\in\mathcal S_{\mathcal K}\).

Put
\[
b_0=A^{\mathsf T}z_0,\qquad
a_0=\|b_0\|_{W^{-1}}.
\]

Choose
\[
p_0=
\begin{cases}
\displaystyle\frac{\min\{\eta_{\mathrm{jac}},a_0\}}{a_0}b_0,
&a_0>0,\\[2mm]
0,&a_0=0.
\end{cases}
\]

For \(i=1,2\), construct the compatible errors
\[
e_i(u)=
-z_i\left(\langle p_0,u\rangle+
\frac{L_{\mathrm{lip}}}{2}\|u\|_W^2\right).
\]

Let \(\Pi\) select these models with probabilities \(p\) and \(1-p\).

For every \(u\),
\[
\begin{aligned}
\mathbb E_\Pi\ell_F^{\mathcal K}(u;b_{\mathrm{tgt}})
&\ge
p\langle z_1,x-Au-e_1(u)\rangle\\
&\quad+
(1-p)\langle z_2,x-Au-e_2(u)\rangle\\
&=
\langle z_0,x-Au\rangle+\langle p_0,u\rangle
+\frac{L_{\mathrm{lip}}}{2}\|u\|_W^2.
\end{aligned}
\]

Minimizing the right-hand side gives
\[
\langle z_0,x\rangle-g_R^*(a_0)=v_+
\]
by the same radial computation as in Theorem 15.

Thus
\[
V_{\mathrm{model,mix}}\ge v_+.
\]

The reverse inequality follows because a common edit attaining \(v_+\) works against every mixture.

Finally, the constructed mixture supplies a lower bound of \(v_+\) against every randomized editor, since integrating an inequality valid for every \(u\) preserves it. A deterministic optimal common edit gives the reverse inequality. This proves (143). \(\square\)

### The three values must remain distinct

The preceding results establish, for the full isotropic class,
\[
\boxed{
v_*
=
v_{*,\mathrm{low}}
\le
V_{\mathrm{dir,mix}}
=
v_{*,\mathrm{up}}
\le
V_{\mathrm{model,mix}}
=
v_+.
}
\tag{145}
\]

Randomizing dual directions closes the radial minimax relaxation.

Randomizing actual models against an uninformed editor closes the common-edit game.

Neither statement licenses replacing the deterministic \(v_*\) by the randomized value.

---

# Part XV. EXPLICIT_COUNTEREXAMPLES to the original Target Lemma 1.2

## 37. Exact PEP widths and positive \(d_{\mathcal K}\) do not imply equality

Take
\[
m_{\mathrm{obj}}=2,\quad m_{\mathrm{prot}}=0,
\]
\[
W=1,\quad R_{\mathrm{ball}}=1,\quad
\widehat D=I_2,
\]
\[
F(0)=0,\qquad b_{\mathrm{tgt}}=(2,0).
\]

Consider the restricted compatible family
\[
F_s(u)=(u,su),\qquad -\frac12\le s\le\frac12.
\]

The nominal Jacobian is
\[
A=\begin{pmatrix}1\\0\end{pmatrix}.
\]

All models are linear, so \(L_{\mathrm{lip}}=0\). Their Jacobian uncertainty is bounded by
\[
\eta_{\mathrm{jac}}=\frac12.
\]

The exact PEP intervals are
\[
F_1(u)=u,\qquad
F_2(u)\in[-|u|/2,|u|/2].
\]

Thus the PEP widths are exact and centered on the nominal model:
\[
g_{\mathrm{eff}}(r)=g(r)=\frac r2.
\]

The nominal signed distance is
\[
d_{\mathcal K}(r)=2-r,\qquad 0\le r\le1.
\]

Consequently,
\[
r^*=1,\qquad
d_{\mathcal K}(r^*)=1>0,
\]
and
\[
v_{*,\mathrm{up}}(g_{\mathrm{eff}})
=
\min_{0\le r\le1}\left(2-r+\frac r2\right)
=\frac32.
\]

But the true loss is
\[
\ell_{F_s}^{\mathcal K}(u;b_{\mathrm{tgt}})
=
\sqrt{(2-u)^2+s^2u^2}.
\]

For each \(s\), its unconstrained minimizing edit is
\[
u=\frac{2}{1+s^2}>1,
\]
so the constrained minimum is attained at \(u=1\).

Hence
\[
\boxed{
v_*=v_+=\sqrt{1+\frac14}
=\frac{\sqrt5}{2}
<
\frac32=v_{*,\mathrm{up}}.
}
\tag{146}
\]

All geometric hypotheses of the proposed upper-certification claim hold, including the nonnegative signed distance at the minimizing radius.

The failure occurs because the unstructured scalar error radius allows fictitious uncertainty in the objective-residual direction. The actual compatible uncertainty is orthogonal to that direction.

Therefore the equality
\[
v_*=v_{*,\mathrm{up}}
\]
cannot hold for arbitrary \(\mathcal V_{\mathrm{compat}}\). A suitable richness or extremizer-realizability hypothesis is indispensable.

---

## 38. Negative signed distance need not imply a pure-dual kink gap

Take the scalar purely objective model
\[
A=1,\quad x=\frac34,\quad
R=1,\quad
\eta_{\mathrm{jac}}=0,\quad
L_{\mathrm{lip}}=1.
\]

Then
\[
g(r)=\frac12r^2,
\qquad
d_{\mathcal K}(r)=\frac34-r.
\]

The signed objective is
\[
g(r)+d_{\mathcal K}(r)
=
\frac12r^2+\frac34-r,
\]
minimized at \(r^*=1\).

There,
\[
d_{\mathcal K}(1)=-\frac14,
\qquad
g(1)+d_{\mathcal K}(1)=\frac14.
\]

Nevertheless the positive dual direction has slope \(a_z=1=g'(1)\). Thus
\[
v_*=v_{*,\mathrm{low}}=v_{*,\mathrm{up}}=\frac14.
\]

The common-edit value is instead
\[
\begin{aligned}
v_+
&=\min_{0\le r\le1}
\left\{\frac12r^2+\left[\frac34-r\right]_+\right\}\\
&=\frac12\left(\frac34\right)^2\\
&=\frac9{32}.
\end{aligned}
\]

Therefore
\[
\boxed{
v_*=\frac14<\frac9{32}=v_+,
\qquad
\Delta_{\mathrm{kink}}=0.
}
\tag{147}
\]

This distinguishes the pure-dual kink gap from the distinct gap caused by requiring a common edit against an unknown model.

---

## 39. Circular posterior concentration does not imply narrow PEP intervals

Let \(M\ge2\) be an integer, and suppose the read identifies the sector
\[
g\in
\left[
\frac{2\pi j}{M},\frac{2\pi(j+1)}{M}
\right)
\]
containing a uniform circular nuisance.

Conditioned on the sector, the circular posterior resultant is
\[
\left|\mathbb E[e^{ig}\mid j]\right|
=
\frac{\sin(\pi/M)}{\pi/M}.
\]

Hence
\[
1-\left|\mathbb E[e^{ig}\mid j]\right|
=O(M^{-2}).
\]

Now define
\[
F_g(u)=u\cos(Mg),\qquad |u|\le1.
\]

The map is linear in \(u\), so \(L_{\mathrm{lip}}=0\). But within every posterior sector, \(Mg\) covers an entire period. Thus
\[
F_g(1)\in[-1,1],
\]
and its exact PEP half-width at \(u=1\) is \(1\), independently of \(M\).

The posterior first-harmonic dispersion tends to zero while the response uncertainty stays maximal.

Therefore neither posterior concentration nor \(C^{1,1}\) regularity in the edit variable suffices to establish a shrinking PEP envelope. One needs angular regularity, harmonic restrictions, or a direct certified PEP calculation.

---

# Part XVI. Strongest corrected Target Lemma 1.2

## 40. Final theorem statement

### **PROVED_EXACT — Joint Archive–Query–Cone Upper Certification**

Fix \(\delta_{\mathrm{err}}\in(0,1)\). Suppose:

1. The same admissible archive and schedule satisfy
   \[
   k_{\mathrm{read}}\ge
   K^*(\varepsilon_{\mathrm{arch}},\tau_{\mathrm{L2}})
   \]
   and actually achieve
   \[
   D_k\le b_{\mathrm{L2}}+\tau_{\mathrm{L2}}.
   \]

2. The post-read confidence family \(\mathcal V_{\mathrm{compat}}(\mathscr H)\) contains the actual response model with probability at least \(1-\delta_{\mathrm{err}}\).

3. Conditional on the transcript, the compatible response errors are continuous on the full edit ball, share the baseline and nominal Jacobian used in (87), and obey a certified radius
   \[
   \|e_F(u)\|_2
   \le\gamma(\|u\|_W).
   \]

4. The radius \(\gamma\) is continuous and nondecreasing. It may be \(g\), a correctly centered \(g_{\mathrm{eff}}\), or the corrected PEP radius (96).

5. The pure-text bypass is exact in the sense that
   \[
   P_{\mathrm{NL}}^{\theta_0+Su}(\cdot\mid x)
   =
   P_{\mathrm{NL}}^{\theta_0}(\cdot\mid x)
   \]
   for every pure-text input \(x\) when \(\mathsf m_{\mathrm{gate}}=0\).

Then the following conclusions hold.

### A. Model-adaptive upper certification

If
\[
\boxed{
\min_{0\le r\le R_{\mathrm{ball}}}
\{\gamma(r)+d_{\mathcal K}(r)\}
\le\tau_{\mathrm{M01}},
}
\tag{148}
\]
then
\[
\boxed{
v_*\le\tau_{\mathrm{M01}}.
}
\tag{149}
\]

No nonnegative-signed-distance assumption is required for (149).

If \(\gamma\) is additionally convex, the stronger bound is
\[
\boxed{
v_*
\le
\left[
\max_{z\in\mathcal S_{\mathcal K}}
\{\alpha_z-\gamma_R^*(a_z)\}
\right]_+.
}
\tag{150}
\]

### B. Common-edit upper certification

If
\[
\boxed{
\min_{0\le r\le R_{\mathrm{ball}}}
\{\gamma(r)+[d_{\mathcal K}(r)]_+\}
\le\tau_{\mathrm{M01}},
}
\tag{151}
\]
then a common edit exists satisfying
\[
\boxed{
v_+\le\tau_{\mathrm{M01}}.
}
\tag{152}
\]

A sufficient special case is that an optimizer \(r^*\) of (148) satisfies
\[
d_{\mathcal K}(r^*)\ge0.
\tag{153}
\]

### C. Exact equality under isotropic richness

When
\[
\mathcal V_{\mathrm{compat}}=\mathcal V_{\mathrm{iso}},
\qquad \gamma=g,
\]
the exact equality is
\[
\boxed{
v_*=v_{*,\mathrm{low}}(g)
=v_{*,\mathrm{up}}(g)-\Delta_{\mathrm{kink}}.
}
\tag{154}
\]

The kink gap is given exactly by (126), with explicit upper bounds (130)–(132).

If an optimizer \(r^*\) satisfies \(d_{\mathcal K}(r^*)\ge0\), then
\[
\boxed{
v_*=v_{*,\mathrm{up}}(g)=v_+.
}
\tag{155}
\]

More generally, equality with \(v_{*,\mathrm{up}}\) follows whenever the pure-active-slope condition of Theorem 17 holds.

### D. Hard safety

A common-edit certificate with literal protected non-regression requires, in addition to the objective guarantee,
\[
F_{\mathrm{prot}}(u)\ge-\tau_{\mathrm{reg}}\mathbf1.
\]

A sufficient PEP condition is (100) together with
\[
B_{\mathrm{PEP}}(u)\le\tau_{\mathrm{M01}}.
\tag{156}
\]

For the isotropic radius model, writing \(r=\|u\|_W\), a direct sufficient condition is
\[
\|(x-Au)_{\mathrm{obj}}\|_2+\gamma(r)
\le\tau_{\mathrm{M01}},
\tag{157}
\]
\[
(x-Au)_{\mathrm{prot}}
\le-\gamma(r)\mathbf1.
\tag{158}
\]

These conditions are necessary and sufficient for pointwise robustness against the entire whitened Euclidean error ball of radius \(\gamma(r)\).

### E. Exact bypass

Whenever \(\mathsf m_{\mathrm{gate}}=0\),
\[
\boxed{
\mathrm{KL}_{\mathrm{NL}}=0.
}
\tag{159}
\]

Consequently, the archive-recovery guarantee, the appropriate post-read editing certificate, and the exact text bypass hold simultaneously on the stated model-coverage event.

### Proof

Parts A and B follow from Theorems 13 and 14.

For the special condition (153), evaluate (105) at the same minimizing radius \(r^*\):
\[
V_{\mathrm{common}}(\gamma)
\le \gamma(r^*)+[d_{\mathcal K}(r^*)]_+
=\gamma(r^*)+d_{\mathcal K}(r^*).
\]

This proves (152) under (148) and (153).

Part C follows from Theorems 15–17.

Part D follows from coordinatewise maximization over the PEP box or, for (157)–(158), over the Euclidean error ball. An adversary can allocate the entire norm budget to increasing the objective residual in its existing direction or to worsening any single protected coordinate. Conversely, no error of norm at most \(\gamma(r)\) can increase either quantity by more than \(\gamma(r)\).

Part E follows because equality of the pure-text conditional probability distributions implies
\[
D_{\mathrm{KL}}(
P_{\mathrm{NL}}^{\theta_0+Su}(\cdot\mid x)
\|
P_{\mathrm{NL}}^{\theta_0}(\cdot\mid x))
=0
\]
for every pure-text input. Integration over inputs preserves zero.

All geometric conclusions are deterministic conditional on a transcript and its certified compatible family. By the coverage hypothesis, the actual model belongs to that family with probability at least \(1-\delta_{\mathrm{err}}\). Therefore the resulting common-edit guarantee applies to the actual model on that event. \(\square\)

### Important operational qualification

The model-adaptive statement \(v_*\le\tau_{\mathrm{M01}}\) asserts that each compatible model admits a suitable edit. It does not necessarily supply an implementable edit to a policy that cannot distinguish those models.

For an archive-tree-edit pipeline whose only model information is its transcript, the correct certification target is ordinarily (151), (156), or an equivalent robust common-edit condition.

---

## 41. Optional exact hard-safety extension of the fixed-point proof

Instead of treating hard safety separately, define the objective-tolerance tube
\[
\mathcal C_{\tau}
=
\left\{
y:
\|y_{\mathrm{obj}}\|_2\le\tau_{\mathrm{M01}},
\quad y_{\mathrm{prot}}\le0
\right\}.
\]

Then
\[
x-Au-e_F(u)\in\mathcal C_\tau
\]
is exactly the conjunction of:

- objective loss at most \(\tau_{\mathrm{M01}}\);
- hard protected safety.

The support function of this tube is, on the dual cone,
\[
\sigma_{\mathcal C_\tau}(z)
=
\tau_{\mathrm{M01}}\|z_{\mathrm{obj}}\|_2.
\]

Its distance satisfies
\[
\operatorname{dist}(y,\mathcal C_\tau)
=
\max_{z\in\mathcal Z_{\mathcal K}}
\left\{
\langle z,y\rangle
-\tau_{\mathrm{M01}}\|z_{\mathrm{obj}}\|_2
\right\}.
\tag{160}
\]

To prove this, the upper bound follows since for every \(c\in\mathcal C_\tau\),
\[
\langle z,y\rangle-\sigma_{\mathcal C_\tau}(z)
\le\langle z,y-c\rangle\le\|y-c\|_2.
\]
For \(y\notin\mathcal C_\tau\), choose its projection \(c_*\) and normalized residual \(z=(y-c_*)/\|y-c_*\|_2\). The projection optimality inequality implies that \(c_*\) maximizes \(\langle z,c\rangle\) over the tube, giving equality. For \(y\) inside the tube, \(z=0\) gives equality.

The frozen-error argument of Theorem 14 applies unchanged to the distance from this closed convex tube. The error construction (122) still achieves the corresponding lower bound.

Therefore, in the full isotropic class,
\[
\boxed{
\sup_F\min_{\|u\|_W\le R}
\operatorname{dist}(x-Au-e_F(u),\mathcal C_\tau)
=
\left[
\max_{z\in\mathcal S_{\mathcal K}}
\left\{
\alpha_z
-\tau_{\mathrm{M01}}\|z_{\mathrm{obj}}\|_2
-g_R^*(a_z)
\right\}
\right]_+.
}
\tag{161}
\]

In particular, the exact model-adaptive hard-safe feasibility condition is
\[
\boxed{
\alpha_z
\le
\tau_{\mathrm{M01}}\|z_{\mathrm{obj}}\|_2
+
g_R^*(a_z)
\qquad
\forall z\in\mathcal S_{\mathcal K}.
}
\tag{162}
\]

This is stronger and logically cleaner than interpreting a small soft conic distance as literal non-regression.

---

# Part XVII. Lean 4.36.0 formalization plan

## 42. Formalization boundary

The most efficient initial formalization separates five layers:

1. Finite-distribution KL algebra.
2. Pinsker and centered-score leakage.
3. Orbit-sum conic projection.
4. Scalar convex-conjugate and kink-gap algebra.
5. Finite-dimensional fixed-point and minimax analysis.

The first four can be developed largely independently of the measure-theoretic Haar formalization.

**Verification status:** I do not have a Lean 4.36.0 compiler or the actual `EMFF.UnifiedCore` repository available in this conversation. The following are explicit Lean declaration interfaces, candidate proof terms for the elementary algebraic core, and proof plans for the analytic lemmas. They contain no proof placeholders in the candidate proof-term blocks. They should not be represented as a compiler-verified build until tested against the pinned Mathlib revision.

Use the following prelude:

```lean
import Mathlib

open scoped BigOperators

noncomputable section

namespace EMFF.UnifiedCore
```

---

## 43. Finite KL definition and exact chain rule

Define a real-valued finite KL sum. Absolute-continuity hypotheses must accompany it, because `Real.log 0` is totalized in Lean and does not represent infinite KL.

```lean
def ac1KL {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) : ℝ :=
  ∑ i, p i * Real.log (p i / q i)
```

### Candidate complete proof term: finite KL chain rule

```lean
theorem ac1KL_chain
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p q : ι → ℝ)
    (K L : ι → κ → ℝ)
    (hAC : ∀ i, p i ≠ 0 → q i ≠ 0)
    (hKAC : ∀ i j, p i ≠ 0 → K i j ≠ 0 →
      L i j ≠ 0)
    (hK : ∀ i, ∑ j, K i j = 1) :
    ac1KL
      (fun ij : ι × κ => p ij.1 * K ij.1 ij.2)
      (fun ij : ι × κ => q ij.1 * L ij.1 ij.2)
      =
    ac1KL p q +
      ∑ i, p i * ac1KL (K i) (L i) := by
  unfold ac1KL
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  calc
    _ = ∑ j,
        ((p i * Real.log (p i / q i)) * K i j +
          p i * (K i j *
            Real.log (K i j / L i j))) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      by_cases hp : p i = 0
      · simp [hp]
      by_cases hk : K i j = 0
      · simp [hk]
      have hx : p i / q i ≠ 0 :=
        div_ne_zero hp (hAC i hp)
      have hy : K i j / L i j ≠ 0 :=
        div_ne_zero hk (hKAC i j hp hk)
      rw [mul_div_mul_comm, Real.log_mul hx hy]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,
          ← Finset.mul_sum,
          ← Finset.mul_sum,
          hK i,
          mul_one]
```

The mathematical identity formalized is
\[
D(pK\|qL)=D(p\|q)+\sum_i p_iD(K_i\|L_i).
\]

The adaptive chain is obtained by induction on the padded tree depth, applying this theorem to the current history and next response. Predictable action kernels have identical numerators and reference denominators, so their conditional KL contributions vanish.

### Uniform-prior entropy declaration head

```lean
theorem ac1KL_uniform_eq
    {G : Type*} [Group G] [Fintype G]
    (p : G → ℝ)
    (hp : ∀ g, 0 ≤ p g)
    (hn : ∑ g, p g = 1) :
    ac1KL p (fun _ => (Fintype.card G : ℝ)⁻¹)
      =
    Real.log (Fintype.card G : ℝ) +
      ∑ g, p g * Real.log (p g)
```

**Proof plan:**

1. Establish the positivity of \((\mathrm{Fintype.card}\ G:\mathbb R)\) from `Fintype.card_pos` and `exact_mod_cast`.
2. Expand `ac1KL`.
3. Split each summand using `by_cases h : p g = 0`.
4. In the nonzero case, use `Real.log_div` and `Real.log_inv`.
5. Distribute the finite sum using `Finset.sum_add_distrib`.
6. Extract the constant logarithm with `← Finset.sum_mul`.
7. Apply `hn` and finish with `ring`.

The hypotheses deliberately make the distribution normalization and positivity explicit.

---

## 44. Finite Pinsker inequality without an external information-theory API

A convenient formalization route avoids relying on the names or availability of Mathlib's measure-theoretic Pinsker theorem.

Use the scalar KL minorant
\[
\boxed{
3\frac{(x-y)^2}{x+2y}
\le 2\left(x\ln\frac xy-x+y\right)
}
\tag{163}
\]
for \(x\ge0\), \(y>0\).

### Exact declaration heads

```lean
theorem ac1KL_scalar_minorant
    (x y : ℝ)
    (hx : 0 ≤ x)
    (hy : 0 < y) :
    3 * ((x - y)^2 / (x + 2*y))
      ≤
    2 * (x * Real.log (x / y) - x + y)
```

```lean
theorem ac1Pinsker_l1_sq
    {ι : Type*} [Fintype ι]
    (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 < q i)
    (hnp : ∑ i, p i = 1)
    (hnq : ∑ i, q i = 1) :
    (∑ i, |p i - q i|)^2 ≤ 2 * ac1KL p q
```

### Complete mathematical proof of the scalar minorant

For \(t>0\), define
\[
\varphi(t)
=
\ln t-
\frac{(t-1)(5t+1)}{2t(t+2)}.
\]

Differentiation gives
\[
\boxed{
\varphi'(t)
=
\frac{(t-1)^3}{t^2(t+2)^2}.
}
\tag{164}
\]

Thus \(\varphi\) is nonincreasing on \((0,1]\) and nondecreasing on \([1,\infty)\). Since \(\varphi(1)=0\),
\[
\varphi(t)\ge0.
\]

For \(x>0,y>0\), direct algebra gives
\[
2\left(x\ln\frac xy-x+y\right)
-
3\frac{(x-y)^2}{x+2y}
=
2x\varphi(x/y)\ge0.
\]

For \(x=0\), the inequality reduces to
\[
\frac32y\le2y.
\]

This proves (163).

### Lean derivative helper declaration

```lean
def ac1Phi (t : ℝ) : ℝ :=
  Real.log t -
    ((t - 1) * (5*t + 1)) / (2*t*(t + 2))

theorem ac1Phi_hasDerivAt
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt ac1Phi
      ((t - 1)^3 / (t^2 * (t + 2)^2)) t
```

Use:

- `Real.hasDerivAt_log ht.ne'`;
- `hasDerivAt_id'`;
- `HasDerivAt.add_const`;
- `HasDerivAt.sub_const`;
- `HasDerivAt.const_mul`;
- `HasDerivAt.mul`;
- `HasDerivAt.div`;
- `field_simp` followed by `ring`.

For monotonicity, apply `antitoneOn_of_deriv_nonpos` on `Set.Icc t 1` when \(t\le1\), and `monotoneOn_of_deriv_nonneg` on `Set.Icc 1 t` when \(1\le t\).

The denominator positivity follows from `positivity`. The cubic sign can be handled by rewriting
\[
(t-1)^3=(t-1)^2(t-1)
\]
and applying `sq_nonneg`.

### Proof of the finite Pinsker declaration

For each coordinate put
\[
d_i=p_i+2q_i>0.
\]

Cauchy–Schwarz gives
\[
\begin{aligned}
\left(\sum_i|p_i-q_i|\right)^2
&=
\left(
\sum_i\frac{|p_i-q_i|}{\sqrt{d_i}}\sqrt{d_i}
\right)^2\\
&\le
\left(\sum_i\frac{(p_i-q_i)^2}{d_i}\right)
\left(\sum_i d_i\right).
\end{aligned}
\]

Normalization gives
\[
\sum_i d_i=3.
\]

Summing (163),
\[
3\sum_i\frac{(p_i-q_i)^2}{d_i}
\le2D_{\mathrm{KL}}(p\|q),
\]
since the \(-p_i+q_i\) terms sum to zero.

Combine these inequalities to prove `ac1Pinsker_l1_sq`.

The relevant Lean interfaces are:

- `Finset.sum_mul_sq_le_sq_mul_sq`;
- `Finset.sum_le_sum`;
- `Real.sqrt_pos.2`;
- `Real.sq_sqrt`;
- `sq_abs`;
- `Finset.sum_add_distrib`;
- `Finset.sum_sub_distrib`;
- `Finset.mul_sum`.

This route has the advantage that all zero-mass cases appear explicitly in the scalar minorant, while the uniform prior is strictly positive.

---

## 45. Finite centered-score information-to-geometry bridge

### Exact declaration head

```lean
theorem ac1Finite_group_score_sq
    {G H : Type*}
    [Group G] [Fintype G] [Fintype H]
    (w : H → ℝ)
    (p f : H → G → ℝ)
    (q : G → ℝ)
    (A B : ℝ)
    (hA : 0 ≤ A)
    (hw : ∀ h, 0 ≤ w h)
    (hwn : ∑ h, w h = 1)
    (hp : ∀ h g, 0 ≤ p h g)
    (hpn : ∀ h, ∑ g, p h g = 1)
    (hq : ∀ g, 0 < q g)
    (hqn : ∑ g, q g = 1)
    (hcenter : ∀ h, ∑ g, q g * f h g = 0)
    (hamp : ∀ h g, |f h g| ≤ A)
    (hinfo : ∑ h, w h * ac1KL (p h) q ≤ B) :
    (∑ h, w h * (∑ g, p h g * f h g))^2
      ≤ 2 * A^2 * B
```

Here:

- `H` is the finite reachable-history type;
- `w h` is the history probability;
- `p h` is the posterior nuisance distribution;
- `q` is the prior, specialized to Haar-uniform for the group theorem;
- `f h g` is the orbit score evaluated at the edit chosen by history `h`.

### Proof plan

For every `h`, centering gives
\[
\sum_g p_h(g)f_h(g)
=
\sum_g(p_h(g)-q(g))f_h(g).
\]

Apply the triangle inequality and amplitude bound:
\[
\left|\sum_g p_h(g)f_h(g)\right|
\le A\sum_g|p_h(g)-q(g)|.
\]

Square, apply `ac1Pinsker_l1_sq`, and obtain
\[
s_h^2\le2A^2D_{\mathrm{KL}}(p_h\|q).
\]

Apply finite Cauchy–Schwarz to
\[
\sum_h\sqrt{w_h}\,\sqrt{w_h}s_h,
\]
yielding
\[
\left(\sum_h w_hs_h\right)^2
\le
\left(\sum_h w_h\right)\sum_h w_h s_h^2.
\]

Use `hwn`, the pointwise score bound, and `hinfo`.

The entire theorem can be stated without a measurable-space structure because all distributions are finite arrays.

### Candidate complete proof term: final square-root conversion

```lean
theorem ac1Tau_of_score_sq
    {A B x d τ : ℝ}
    (hA : 0 ≤ A)
    (hB : 0 ≤ B)
    (hscore : x^2 ≤ 2 * A^2 * B)
    (hloss : d - x ≤ τ) :
    d - A * Real.sqrt (2 * B) ≤ τ := by
  have hy : 0 ≤ A * Real.sqrt (2 * B) := by
    positivity
  have hs :
      x^2 ≤ (A * Real.sqrt (2 * B))^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * B)]
    nlinarith
  have hx : x ≤ A * Real.sqrt (2 * B) := by
    by_contra! h
    have hxpos : 0 < x := lt_of_le_of_lt hy h
    have hm := mul_pos
      (sub_pos.mpr h)
      (add_pos_of_pos_of_nonneg hxpos hy)
    nlinarith
  linarith
```

To recover the amplitude-capped result, add the independent hypothesis `x ≤ A` and split on whether `Real.sqrt (2 * B) ≤ 1`.

---

## 46. Mixed-orbit conic projection

Use a common finite coordinate type `ι`. The protected subset is a `Finset ι`, and the target vector `c` contains the actual objective targets on objective coordinates and \(-\tau_{\mathrm{reg}}\) on protected coordinates.

```lean
def ac1ConeResidual
    {ι : Type*} [DecidableEq ι]
    (P : Finset ι)
    (t c F : ι → ℝ)
    (i : ι) : ℝ :=
  if i ∈ P then
    max ((c i - F i) / t i) 0
  else
    (c i - F i) / t i
```

### Candidate complete proof term: positive-part Cauchy–Schwarz

```lean
theorem ac1PosPartCS
    {ι : Type*}
    (O : Finset ι)
    (w z : ι → ℝ)
    (x : ℝ)
    (hx : x ≤ ∑ i ∈ O, w i * z i) :
    (max x 0)^2 ≤
      (∑ i ∈ O, (w i)^2) *
      (∑ i ∈ O, (z i)^2) := by
  have hc :
      (∑ i ∈ O, w i * z i)^2 ≤
        (∑ i ∈ O, (w i)^2) *
        (∑ i ∈ O, (z i)^2) :=
    Finset.sum_mul_sq_le_sq_mul_sq O w z
  rcases le_total x 0 with h | h
  · rw [max_eq_right h]
    simpa using
      (sq_nonneg (∑ i ∈ O, w i * z i)).trans hc
  · rw [max_eq_left h]
    have hm :=
      mul_nonneg (sub_nonneg.mpr hx)
        (add_nonneg (h.trans hx) h)
    nlinarith only [hc, hm]
```

### Candidate complete proof term: general mixed-orbit inequality

The weight hypothesis supports both the soft and hard forms of the theorem.

```lean
theorem ac1Mixed_orbit_sq
    {ι : Type*} [DecidableEq ι]
    (O P : Finset ι)
    (t w c F₀ F : ι → ℝ)
    (ht : ∀ i ∈ O, 0 < t i)
    (hw : ∀ i ∈ O,
      w i = t i ∨ (w i = 0 ∧ c i ≤ F i)) :
    (max
      ((∑ i ∈ O, (c i - F₀ i)) -
       (∑ i ∈ O, (F i - F₀ i)))
      0)^2
      ≤
    (∑ i ∈ O, (w i)^2) *
    (∑ i ∈ O, (ac1ConeResidual P t c F i)^2) := by
  apply ac1PosPartCS
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum ?_
  intro i hi
  have hti := ht i hi
  rcases hw i hi with hwi | ⟨hwi, hsafe⟩
  · rw [hwi]
    have hr :
        (c i - F i) / t i ≤
        ac1ConeResidual P t c F i := by
      unfold ac1ConeResidual
      split
      · exact le_max_left _ _
      · exact le_rfl
    calc
      _ = c i - F i := by ring
      _ = t i * ((c i - F i) / t i) := by
        field_simp [hti.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr hti.le
  · rw [hwi, zero_mul]
    linarith
```

The soft specialization is
```lean
w := t
```
with
```lean
hw := fun i hi => Or.inl rfl
```

The hard-safety specialization is
```lean
w := fun i => if i ∈ P then 0 else t i
```
and uses the protected-coordinate assumptions
\[
c_i=-\tau_{\mathrm{reg}}\le F_i.
\]

The proof is deliberately written in squared form. This avoids premature division and square-root side conditions.

---

## 47. Pure objective orbit inequality

### Candidate complete proof term

```lean
theorem ac1Pure_orbit_sq
    {ι : Type*}
    (O : Finset ι)
    (t c F₀ F : ι → ℝ)
    (ht : ∀ i ∈ O, 0 < t i) :
    ((∑ i ∈ O, (c i - F₀ i)) -
     (∑ i ∈ O, (F i - F₀ i)))^2
      ≤
    (∑ i ∈ O, (t i)^2) *
    (∑ i ∈ O, ((c i - F i) / t i)^2) := by
  have he :
      (∑ i ∈ O, (c i - F₀ i)) -
      (∑ i ∈ O, (F i - F₀ i))
      =
      ∑ i ∈ O,
        t i * ((c i - F i) / t i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hn := (ht i hi).ne'
    field_simp [hn] <;> ring
  rw [he]
  exact Finset.sum_mul_sq_le_sq_mul_sq
    O t (fun i => (c i - F i) / t i)
```

### Exact-blindness corollary declaration head

```lean
theorem ac1Pure_orbit_blind_sq
    {ι : Type*}
    (O : Finset ι)
    (t c F₀ F : ι → ℝ)
    (ht : ∀ i ∈ O, 0 < t i)
    (hblind :
      ∑ i ∈ O, (F i - F₀ i) = 0) :
    (∑ i ∈ O, (c i - F₀ i))^2
      ≤
    (∑ i ∈ O, (t i)^2) *
    (∑ i ∈ O, ((c i - F i) / t i)^2)
```

Its proof is simply to instantiate `ac1Pure_orbit_sq` and rewrite `hblind` and `sub_zero`.

---

## 48. Disjoint-orbit quadrature

A useful abstraction is to separate the individual orbit proof from the aggregation proof.

### Exact declaration head

```lean
theorem ac1Orbit_quadrature
    {ι ρ : Type*} [DecidableEq ι]
    (R : Finset ρ)
    (E : Finset ι)
    (O : ρ → Finset ι)
    (y : ι → ℝ)
    (d : ρ → ℝ)
    (hsub : ∀ r ∈ R, O r ⊆ E)
    (hdisj : ∀ r ∈ R, ∀ s ∈ R,
      r ≠ s → Disjoint (O r) (O s))
    (hloc : ∀ r ∈ R,
      (d r)^2 ≤ ∑ i ∈ O r, (y i)^2) :
    (∑ r ∈ R, (d r)^2)
      ≤ ∑ i ∈ E, (y i)^2
```

**Proof plan:**

1. Apply `Finset.sum_le_sum` to `hloc`.
2. Rewrite the disjoint double sum as a sum over `R.biUnion O` using `Finset.sum_biUnion`.
3. Prove `R.biUnion O ⊆ E` using `Finset.mem_biUnion` and `hsub`.
4. Apply `Finset.sum_le_sum_of_subset_of_nonneg`.
5. Discharge nonnegativity with `sq_nonneg`.

The scaled local quantity \(d_r\) can be instantiated as
\[
\frac{|c_r-h_r|}{s_r}
\quad\text{or}\quad
\frac{[c_r-h_r]_+}{\sigma_r}
\]
after proving positivity of the appropriate denominator.

---

## 49. Scalar kink-gap algebra

The most reusable decomposition is an abstract numerical theorem that does not depend on Hilbert-space machinery.

### Candidate complete proof term

```lean
theorem ac1Kink_gap_pospart
    (m M : ℝ)
    (h : M ≤ m) :
    max m 0 - max M 0 =
      min (max m 0) (m - M) := by
  rcases le_total m 0 with hm | hm
  · have hM : M ≤ 0 := h.trans hm
    rw [max_eq_right hm, max_eq_right hM]
    rw [min_eq_left (by linarith : 0 ≤ m - M)]
    ring
  · rw [max_eq_left hm]
    rcases le_total M 0 with hM | hM
    · rw [max_eq_right hM]
      rw [min_eq_left (by linarith : m ≤ m - M)]
      ring
    · rw [max_eq_left hM]
      rw [min_eq_right (by linarith : m - M ≤ m)]
```

The identity formalizes the positive-part clipping in (126).

### Quadratic conjugate declaration head

```lean
theorem ac1Quadratic_fenchel_gap
    (η L r a G : ℝ)
    (hL : 0 < L)
    (hG : G ≤ (a - η)^2 / (2*L)) :
    η*r + L*r^2/2 - a*r + G
      ≤
    (a - (η + L*r))^2 / (2*L)
```

The proof rewrites the desired inequality using
\[
\eta r+\frac L2r^2-ar+
\frac{(a-\eta)^2}{2L}
=
\frac{(a-\eta-Lr)^2}{2L}.
\]

After applying `hG`, the identity is discharged by
```lean
field_simp [hL.ne'] <;> ring
```

The hypothesis `hG` is exactly the restriction inequality
\[
g_R^*(a)\le\frac{(a-\eta)^2}{2L}
\]
obtained by enlarging the conjugate's domain from \([0,R]\) to \(\mathbb R\).

### Two-active-slope estimate declaration head

```lean
theorem ac1Nearest_active_slope_sq
    (a₋ a₊ s : ℝ)
    (h₁ : a₋ ≤ s)
    (h₂ : s ≤ a₊) :
    min ((s - a₋)^2) ((a₊ - s)^2)
      ≤ (a₊ - a₋)^2 / 4
```

Split on
```lean
le_total (s - a₋) (a₊ - s)
```
and use the smaller nonnegative distance together with the fact that it is at most half the interval length. The final step is `nlinarith`.

Combining the two lemmas yields the factor \(1/(8L_{\mathrm{lip}})\) in (131).

---

## 50. Fixed-point formalization interface

The analysis-heavy portion should be separated from the finite algebra.

Using a finite Euclidean edit space, one possible declaration interface is:

```lean
abbrev AC1Edit (p : ℕ) :=
  EuclideanSpace ℝ (Fin p)
```

The \(W\)-weighted ball can be transferred to the Euclidean ball through a fixed linear isometry after constructing the whitening transformation. Alternatively, work with the existing M01 weighted norm abstraction.

### Frozen-error selection lemma declaration head

```lean
theorem ac1Frozen_minimizer
    {p : ℕ}
    (R : ℝ)
    (hR : 0 ≤ R)
    (Q : AC1Edit p → AC1Edit p → ℝ)
    (hcont :
      Continuous
        (fun uv : AC1Edit p × AC1Edit p =>
          Q uv.1 uv.2))
    (hconv :
      ∀ u ∈ Metric.closedBall (0 : AC1Edit p) R,
        ConvexOn ℝ
          (Metric.closedBall (0 : AC1Edit p) R)
          (Q u)) :
    ∃ u ∈ Metric.closedBall (0 : AC1Edit p) R,
      ∀ v ∈ Metric.closedBall (0 : AC1Edit p) R,
        Q u u ≤ Q u v
```

The proof obligations are:

1. Compactness of the closed ball in finite-dimensional Euclidean space.
2. Existence and uniqueness of the regularized minimizer.
3. Continuity of that minimizer as a function of the frozen input.
4. A finite-dimensional closed-ball fixed-point theorem.
5. Compactness extraction as the regularization parameter tends to zero.

These are genuine formalization obligations; a convexity theorem or Sion minimax lemma alone does not establish this declaration.

### Abstract pure-dual bound

It is useful to prove the deterministic algebraic conclusion separately from the frozen-point existence theorem.

```lean
theorem ac1Pure_dual_of_linearized_min
    {E Z : Type*}
    (K : Set E)
    (S : Set Z)
    (loss : E → ℝ)
    (L : Z → E → ℝ)
    (γ : E → ℝ)
    (u : E)
    (z : Z)
    (hK : u ∈ K)
    (hS : z ∈ S)
    (hbound : loss u ≤ L z u + γ u)
    (hopt : ∀ v ∈ K,
      L z u + γ u ≤ L z v + γ v) :
    ∀ v ∈ K, loss u ≤ L z v + γ v := by
  intro v hv
  exact hbound.trans (hopt v hv)
```

This is the final order-theoretic step of Theorem 14. The substantive analytic work is obtaining the fixed point and its correctly linearized minimizer, not this last transitivity step.

The core formalization should not introduce an unproved axiom equating the pure sphere game and its randomized convexification. The rational kink witness demonstrates that such an axiom would be false.

Close the namespace and section after the declarations:

```lean
end EMFF.UnifiedCore

end
```

---

# Part XVIII. OBS-2 — Non-equivariant discretization leakage

## 51. What quantization can and cannot do to mutual information

Let \(Z\) be the physical observation and \(Q_{\mathrm{ADC}}\) a deterministic, nuisance-independent quantizer.

If
\[
g\longrightarrow Z\longrightarrow Q_{\mathrm{ADC}}(Z)
\]
is a Markov chain, then
\[
\boxed{
I(g;Q_{\mathrm{ADC}}(Z))\le I(g;Z).
}
\tag{165}
\]

Therefore deterministic quantization cannot create more information about \(g\) than was present in its input.

It can, however:

- violate an intended equivariance identity;
- expose coordinate-frame information that an invariant frontend would have discarded;
- invalidate the reference channel used to justify \(\bar I_{\mathrm{sym}}\);
- invalidate the Haar-neutrality condition;
- produce large geometric error under rotations even when the underlying analog representation is equivariant.

The observed ADC drift in E2 is evidence of an implementation-level equivariance failure. It is not, by itself, a proof of information creation.

### Quantitative repair

Suppose exact Haar neutrality is replaced by
\[
\sup_{u\in U_{\mathrm{act}}}
\left\|
\int H(g,u)\,d\mu_G(g)
\right\|_2
\le\varepsilon_{\mathrm{eq}}.
\tag{166}
\]

Define
\[
\overline H(u)=\int H(g,u)\,d\mu_G(g),
\qquad
H^\circ(g,u)=H(g,u)-\overline H(u).
\]

Then \(H^\circ\) is exactly Haar-neutral. If
\[
A^\circ=
\sup_{\lambda\in\mathcal L,g,u}
|\lambda^{\mathsf T}H^\circ(g,u)|,
\]
the corrected finite-group inequality is
\[
\boxed{
\mathbb E\ell_{F_g}^{\mathcal K}
\ge
\left[
\Delta_{\mathrm{orb},2}^{\mathrm{joint}}
-\varepsilon_{\mathrm{eq}}
-A^\circ\rho_N(\mathcal B)
\right]_+.
}
\tag{167}
\]

### Proof

For every \(\lambda\in\mathcal L\),
\[
\begin{aligned}
\mathbb E\lambda^{\mathsf T}H(g,U)
&=
\mathbb E\lambda^{\mathsf T}\overline H(U)
+
\mathbb E\lambda^{\mathsf T}H^\circ(g,U)\\
&\le
\varepsilon_{\mathrm{eq}}
+A^\circ\rho_N(\mathcal B).
\end{aligned}
\]

Insert this in (24) and maximize over \(\lambda\). \(\square\)

An analogous statement holds for \(U(1)\), using the appropriate centered-score or first-harmonic information envelope.

This gives OBS-2 an explicit error-budget term rather than treating it as an informal caveat.

---

# Part XIX. OPEN_FRONTIER — What genuinely remains for Capsule 3

## 52. The unrestricted-column-multiplicity problem

The supplied archive theorem establishes
\[
K^*\asymp_{C_0}\mathcal U_{\mathrm{L2}}
\]
under a per-word column-multiplicity restriction of the form
\[
\operatorname{mult}(j)\le C_0k_{\mathrm{read}}.
\]

The unrestricted extension would require a theorem of the form
\[
\boxed{
c\,\mathcal U_{\mathrm{L2}}
\le
K^*_{\mathrm{unres}}
(\varepsilon_{\mathrm{arch}},\tau_{\mathrm{L2}})
\le
C\,\mathcal U_{\mathrm{L2}},
}
\tag{168}
\]
with constants uniform over the intended unrestricted admissible instance class and the relevant asymptotic parameter regime.

The present capsule supplies neither:

- a multiplicity-free control of correlated adaptive reads;
- a replacement for the combinatorial counting lemma used under \(C_0k_{\mathrm{read}}\);
- nor a counterexample showing that the unrestricted rate differs.

Consequently, substituting a multiplicity-free explicit asymptotic expression for \(K^*\) in (82) remains unjustified.

### Direction-of-inequality qualification

There is an important distinction between two possible meanings of “remove the multiplicity restriction.”

If the restriction is imposed on the **allowed schedules**, and removing it only enlarges the set of candidate schedules, then
\[
K^*_{\mathrm{unres}}\le K^*_{\mathrm{restricted}}.
\]

In that setting, an existential upper bound proved using a restricted schedule remains valid in the unrestricted optimization problem. The potentially difficult direction is the unrestricted lower bound.

If instead the restriction is an assumption on the **input instances or observation architecture**, removing it enlarges the class of instances on which the theorem must hold. A uniform upper bound may indeed fail or require a new proof.

The precise `R304-L2` statement is needed to identify which direction Capsule 3 must establish.

---

## 53. Missing source–nuisance coupling is a separate obstruction

The following relationships cannot be deduced from the results in Capsule 1:
\[
\Sigma_{\mathrm{KL}}^{(4)}
\Longrightarrow I(g;\mathscr H),
\]
\[
D_k\le b_{\mathrm{L2}}+\tau_{\mathrm{L2}}
\Longrightarrow H(g\mid\mathscr H)\le\eta_{\mathrm{res}},
\]
or
\[
G_{\mathrm{greedy}}\text{ large}
\Longrightarrow
\mathbb E\left|\mathbb E[e^{ig}\mid\mathscr H]\right|
\text{ large}.
\]

### Explicit independence obstruction

Take any archive-reading experiment satisfying the original binary-bank assumptions.

Adjoin an independent nuisance
\[
g\sim\mu_G
\]
that does not influence the archive or the read responses.

The archive slack, four-KL identity, stopping depth, and recovery errors remain unchanged.

But
\[
I(g;\mathscr H)=0
\]
at every read depth.

Conversely, one may adjoin an independent nuisance-identification channel without improving the binary-bank recovery problem.

Thus even a complete solution of the unrestricted archive multiplicity problem would not automatically provide the missing source–nuisance information coupling.

A separate bridge theorem is necessary, for example:

> **Required bridge hypothesis.** For the specified common physical channel family, every schedule attaining the L2 recovery distortion must also satisfy a quantitative lower bound on nuisance-relevant information, or a quantitative upper bound on the post-read compatible radius.

Possible mathematical forms are
\[
I(g;\mathscr H_k)
\ge
\mathcal I_{\min}
(\varepsilon_{\mathrm{arch}},D_k,k),
\]
or, more operationally,
\[
\Pr\left\{
\forall r\in[0,R]:
\gamma_{\mathrm{PEP}}(r)
\le
\Gamma(r;\varepsilon_{\mathrm{arch}},k)
\right\}
\ge1-\delta_{\mathrm{err}}.
\]

Neither follows from the given 4-KL identity alone.

---

## 54. Residual-obstruction matrix

| Obstruction | Status after the present correction | Requires Capsule 3? |
|---|---|---|
| Actual adaptive MI chain rule | **CLOSED** by Theorem 1 | No |
| Product-reference \(\delta_0\) accounting | **CLOSED conditionally** by Theorem 2 | No; reference compatibility must be specified |
| Finite-group \(\ln N\) normalization | **DISPROVED and replaced** | No |
| Sharp bounded-score Pinsker dependence | **CLOSED** by Theorem 5 | No |
| Mixed orbit and conic projection | **CLOSED** by Theorem 3 | No |
| Exact first-harmonic circular information envelope | **CLOSED** by Theorem 7 | No |
| Optimal exponential dispersion constant | **CLOSED** by Theorem 8 | No |
| Higher-harmonic blindness | **Original implication disproved**; corrected by Theorem 10 or spectral hypotheses | No |
| \(C^{1,1}\) amplitude calibration | **CLOSED** once baseline Jacobian bounds are included | No |
| OBS-1 deterministic isotropic minimax closure | **CLOSED** by Theorems 14–15 under the stated explicit minimax conventions | No |
| OBS-1 kink-gap formula | **CLOSED** by Theorems 16–17 | No |
| Randomized dual and actual-model mixtures | **CLOSED** by Theorems 18–19 | No |
| Equality for arbitrary PEP-compatible families | **DISPROVED** by (146) | No |
| OBS-2 quantitative equivariance leakage | **CLOSED conditionally** by (167) | No |
| OBS-3 unrestricted-column-multiplicity rate | **OPEN_FRONTIER** | Yes, subject to precise archive theorem |
| Nonseparable archive–nuisance coupling | **OPEN_FRONTIER** without an additional channel/source theorem | Not necessarily; distinct from OBS-3 |
| Repository-identical M01 v2.0 theorem reconciliation | Requires the actual definitions and Track 1A/1B source | No |
| Fully checked Lean 4.36.0 integration | Requires the pinned repository and compilation | No |

---

# Part XX. Recommended canonical replacement for Capsule 1

The following compact pair of statements is what I would recommend placing in the unified theory, with the preceding theorems as supporting lemmas.

## Corrected Target Lemma 1.1

Let the post-read response family be Haar-neutral in the complete-orbit obstruction coordinates, admit the certified amplitude \(A\), and satisfy the actual or reference-compatible adaptive information budget
\[
\mathcal B
=
b_{\mathrm{bits}}\ln2+
k_{\mathrm{read}}\bar I_{\mathrm{sym}}
+\delta_{\mathrm{ref}}.
\]

Then every admissible archive-tree-edit policy attaining expected conic tolerance \(\tau_{\mathrm{M01}}\) satisfies
\[
\boxed{
\tau_{\mathrm{M01}}
\ge
\left[
\Delta_{\mathrm{orb},2}^{\mathrm{joint}}
-
A\,\rho_{G_{\mathrm{sym}}}(\mathcal B)
\right]_+,
}
\tag{169}
\]
where
\[
\rho_{G_{\mathrm{sym}}}(B)=
\begin{cases}
\displaystyle
\inf_{t>0}
\frac{
B+\ln(1-\alpha_N+\alpha_N\cosh t)
}{t},
& |G_{\mathrm{sym}}|=N\ge2,\\[4mm]
r(\kappa_B),
& G_{\mathrm{sym}}=U(1)
\text{ with first-harmonic compatibility},\\[2mm]
\displaystyle
\inf_{t>0}\frac{B+\ln\cosh t}{t},
& G_{\mathrm{sym}}=U(1)
\text{ with general bounded centered responses}.
\end{cases}
\]

Under the whitened single-origin assumptions,
\[
A=
\|P_{\mathrm{orb}}\widehat D\|_{2\to2}
g(R_{\mathrm{ball}}),
\qquad
g(r)=\eta_{\mathrm{jac}}r+\frac{L_{\mathrm{lip}}}{2}r^2
\]
is admissible.

If the same schedule also achieves the specified L2 recovery distortion, then
\[
\boxed{
k_{\mathrm{read}}
\ge
\max\left\{
K^*(\varepsilon_{\mathrm{arch}},\tau_{\mathrm{L2}}),
\left\lceil
\frac{
[\mathcal R_{\mathrm{req}}
-b_{\mathrm{bits}}\ln2-\delta_{\mathrm{ref}}]_+
}{
\bar I_{\mathrm{sym}}
}
\right\rceil
\right\}.
}
\tag{170}
\]

For almost-sure success, the stronger event-based inequalities (56), (57), and, where applicable, (79) are available.

## Corrected Target Lemma 1.2

Let the post-read PEP uncertainty family have simultaneous coverage at least \(1-\delta_{\mathrm{err}}\), and let \(\gamma\) be a correctly centered certified single-origin radius.

Then
\[
\boxed{
v_*
\le
\left[
\min_{0\le r\le R_{\mathrm{ball}}}
\{\gamma(r)+d_{\mathcal K}(r)\}
\right]_+,
}
\tag{171}
\]
and
\[
\boxed{
v_+
\le
\min_{0\le r\le R_{\mathrm{ball}}}
\{\gamma(r)+[d_{\mathcal K}(r)]_+\}.
}
\tag{172}
\]

For convex nondecreasing \(\gamma\),
\[
\boxed{
v_*
\le
\left[
\max_{z\in\mathcal S_{\mathcal K}}
\{
\alpha_z-\gamma_R^*(a_z)
\}
\right]_+.
}
\tag{173}
\]

For the full isotropic \(C^{1,1}\) single-origin model,
\[
\boxed{
v_*
=
\left[
\max_{z\in\mathcal S_{\mathcal K}}
\{
\alpha_z-g_R^*(a_z)
\}
\right]_+
=
v_{*,\mathrm{up}}-\Delta_{\mathrm{kink}}.
}
\tag{174}
\]

If \(r^*\) minimizes \(g+d_{\mathcal K}\) and satisfies
\[
d_{\mathcal K}(r^*)\ge0,
\]
then
\[
\boxed{
v_*=v_{*,\mathrm{up}}=v_+.
}
\tag{175}
\]

When a signed-distance interior kink occurs,
\[
0\le\Delta_{\mathrm{kink}}
\le
\min\left\{
v_{*,\mathrm{up}},
\frac{(a_+-a_-)^2}{8L_{\mathrm{lip}}}
\right\}
\]
for \(L_{\mathrm{lip}}>0\), with the exact formula (126) and the two-direction randomized closure (141).

Hard safety must be certified separately by the protected margins, the exact box test, or the hard-safety tube criterion (162).

Under the exact prefix bypass hypothesis,
\[
\boxed{
\mathsf m_{\mathrm{gate}}=0
\Longrightarrow
\mathrm{KL}_{\mathrm{NL}}=0.
}
\tag{176}
\]

---

**Final assessment:** Capsule 1 can be made mathematically rigorous without waiting for Capsule 3, provided its statistical–geometric bridge, amplitude calibration, uncertainty-set richness, and minimax quantifiers are stated explicitly. The unrestricted archive-depth asymptotics remain a separate open problem. The original normalized entropy correction and arbitrary-family minimax equality, by contrast, are not open conjectures: the explicit counterexamples above show that they are false.
