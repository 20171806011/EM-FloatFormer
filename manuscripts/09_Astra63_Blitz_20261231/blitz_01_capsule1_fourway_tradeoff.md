# Attack Capsule 1: Four-Way Information-Geometry Coupling & Conic Certification

> **Model**: `gpt-6.3-astra` | **Effort**: `max` (async `background=True`) | **Status**: `incomplete` | **Response ID**: `resp_047e67fb550efa8c006b365a29777c87d292970aa668c78548` | **Elapsed**: `1069.03s` | **Usage**: `{"input_tokens": 4799, "input_tokens_details": {"cache_write_tokens": 0, "cache_write_tokens_details": {"ttl_12h_tokens": 0, "ttl_30m_tokens": 0}, "cached_tokens": 4672}, "output_tokens": 48000, "output_tokens_details": {"reasoning_tokens": 43415}, "total_tokens": 52799}`

---

# Capsule 1 — Referee audit and corrected theorems

## Executive verdict

**Neither Target Lemma 1.1 nor Target Lemma 1.2 is valid with its present quantifiers.** There are, however, rigorous corrected versions. In particular, the information-theoretic part can be made substantially sharper, and the single-origin \(C^{1,1}\) minimax problem admits a useful fixed-point argument that resolves more of OBS-1 than the elementary minimax interchange alone.

| Component | Verdict |
|---|---|
| Mutual-information chain rule | **PROVED_EXACT**, with \(b_{\mathrm{bits}}\ln 2\) in nats and no \(\delta_0\) surcharge under the stated *actual conditional* information cap |
| Conditional-product-reference correction | **PROVED_EXACT**, subject to an explicit reference-law compatibility hypothesis |
| Finite-group Pinsker factor divided by \(\ln|G_{\mathrm{sym}}|\) | **FALSE**; explicit counterexample |
| Mixed-orbit conic functional | **PROVED_EXACT**, with stronger Euclidean denominators and quadrature aggregation |
| Constants depending only on \(L_{\mathrm{lip}},R_{\mathrm{ball}},\widehat D\) | **FALSE** when \(L_{\mathrm{lip}}\) bounds the Lipschitz constant of the Jacobian |
| Circular posterior dispersion | **PROVED_EXACT**, including the optimal rate-distortion envelope and optimal exponential constant |
| Circular dispersion implies arbitrary orbit averaging | **FALSE** without a harmonic or comparable structural hypothesis |
| \(v_*=v_{*,\mathrm{up}}\) for arbitrary compatible families | **FALSE**, even with exact PEP widths and \(d_{\mathcal K}(r^*)>0\) |
| Single-origin isotropic \(C^{1,1}\) minimax problem | **PROVED_EXACT** below, including a deterministic fixed-point closure |
| Interior cone kink gap | **PROVED_EXACT**, with an exact gap formula, a quadratic upper bound, and a rational witness |
| Randomized mixture closure | **PROVED_EXACT**, with a distinction between mixing dual directions and mixing actual compatible models |
| Removing unrestricted-column-multiplicity obstruction | **OPEN_FRONTIER**, subject to the precise meaning of the Capsule 3 archive theorem |

**Scope qualification.** The capsule does not supply `SPEC.md`, the definitions of the minimax triad and signed \(d_{\mathcal K}\) from the original M01 source, or the statements of Track 1A/1B from M01 v2.0. I therefore give explicit definitions wherever the capsule leaves them unspecified. In particular, the kink-gap and mixture results below are proved from first principles; I cannot certify that their formulas are textually identical to an unavailable M01 v2.0 theorem.

All logarithms below are natural logarithms.

---

# Part I. PROVED_EXACT — Information budget

## 1. Exact adaptive chain rule

Write
\[
N:=|G_{\mathrm{sym}}|
\]
in the finite-group case.

Let \(g\) have the uniform prior on \(G_{\mathrm{sym}}\), or normalized Haar prior on \(U(1)\). Let \(R_{\mathrm{tape}}\) include all shared randomness and, where necessary, all independent private randomization subsequently used to choose the edit.

Assume
\[
I(g;R_{\mathrm{tape}})=0.
\]

Let \(A_i\) denote the choice of the \(i\)-th read and \(Z_i\) its response. Define
\[
\mathscr H_0=(R_{\mathrm{tape}},M),
\]
and
\[
\mathscr H_i=(\mathscr H_{i-1},A_i,Z_i).
\]

A stopping tree of depth at most \(k_{\mathrm{read}}\) is padded with deterministic null reads after stopping.

The causal-selection hypothesis is
\[
I(g;A_i\mid\mathscr H_{i-1})=0.
\]

The required single-sample information hypothesis is
\[
I(g;Z_i\mid\mathscr H_{i-1}=h,A_i=a)
\le \bar I_{\mathrm{sym}}
\tag{1}
\]
for almost every reachable history and selected action.

Crucially, the history in (1) includes the archive.

### Theorem 1 — Exact information accounting

Under these hypotheses,
\[
\boxed{
I(g;\mathscr H_{k_{\mathrm{read}}})
=
I(g;M\mid R_{\mathrm{tape}})
+
\sum_{i=1}^{k_{\mathrm{read}}}
 I(g;Z_i\mid\mathscr H_{i-1},A_i).
}
\tag{2}
\]

Consequently,
\[
\boxed{
I(g;\mathscr H_{k_{\mathrm{read}}})
\le
b_{\mathrm{bits}}\ln 2+
k_{\mathrm{read}}\bar I_{\mathrm{sym}}.
}
\tag{3}
\]

In the finite-group case,
\[
\boxed{
H(g\mid M,Y_{\mathcal T})
\ge
\left[
\ln N-
b_{\mathrm{bits}}\ln 2-
k_{\mathrm{read}}\bar I_{\mathrm{sym}}
\right]_+.
}
\tag{4}
\]

### Proof

The chain rule gives
\[
\begin{aligned}
I(g;\mathscr H_{k_{\mathrm{read}}})
&=I(g;R_{\mathrm{tape}})
  +I(g;M\mid R_{\mathrm{tape}})\\
&\quad+
\sum_{i=1}^{k_{\mathrm{read}}}
I(g;A_i,Z_i\mid\mathscr H_{i-1}).
\end{aligned}
\]

The first term vanishes. Each summand satisfies
\[
\begin{aligned}
I(g;A_i,Z_i\mid\mathscr H_{i-1})
&=I(g;A_i\mid\mathscr H_{i-1})\\
&\quad+
I(g;Z_i\mid\mathscr H_{i-1},A_i),
\end{aligned}
\]
and the first term on the right vanishes by causality. This proves (2).

Furthermore,
\[
I(g;M\mid R_{\mathrm{tape}})
\le H(M\mid R_{\mathrm{tape}})
\le \ln|\mathcal M|
\le b_{\mathrm{bits}}\ln 2.
\]

Integrating (1) over the reachable history distribution proves (3).

Finally,
\[
H(g\mid\mathscr H_{k_{\mathrm{read}}})
=\ln N-I(g;\mathscr H_{k_{\mathrm{read}}}),
\]
and removing conditioning variables cannot decrease conditional entropy. Nonnegativity of finite conditional entropy gives (4). \(\square\)

### Audit finding

Under the actual conditional-information hypothesis in Target Lemma 1.1, **the addition of \(\delta_0\) is unnecessary**.

Including it is a valid weakening if \(\delta_0\ge0\), but it is not the exact chain rule.

Also, the term \(b_{\mathrm{bits}}\), without the multiplier \(\ln 2\), is not the exact archive contribution when the entropy is measured in nats.

---

## 2. Exactly when a \(\delta_0\) surcharge is justified

The distinction between the actual channel law and a product-reference channel law matters.

For a nonadaptive collection \(Z=(Z_1,\ldots,Z_n)\), and any background \(A\), define
\[
\operatorname{TC}(Z\mid A)
:=
\sum_i H(Z_i\mid A)-H(Z\mid A).
\]

For finite alphabets,
\[
\boxed{
I(g;Z\mid A)
=
\sum_i I(g;Z_i\mid A)
+\operatorname{TC}(Z\mid g,A)
-\operatorname{TC}(Z\mid A).
}
\tag{5}
\]

This follows by expanding the entropies on both sides.

In particular, if
\[
\operatorname{TC}(Z\mid g,A)\le\delta_0,
\]
then
\[
I(g;Z\mid A)
\le \sum_i I(g;Z_i\mid A)+\delta_0.
\]

But the supplied capsule defines
\[
\delta_0=D_{\mathrm{KL}}(P_{T,Z}\,\|\,Q_{\mathrm{ref}}).
\]

This is not automatically a conditional-total-correlation bound given \((g,M,R_{\mathrm{tape}})\).

### Theorem 2 — Adaptive reference-law correction

Let \(P\) be the actual experiment and \(Q\) a reference experiment, with the same causal action-selection kernels. Suppose
\[
D_{\mathrm{KL}}(P_{g,\mathscr H_k}\,\|\,Q_{g,\mathscr H_k})
\le\delta_0.
\tag{6}
\]

At stage \(i\), abbreviate the conditioning history and action by \(h\), and let
\[
p_i(\cdot\mid g,h),\qquad
q_i(\cdot\mid g,h)
\]
be the actual and reference predictive distributions.

Let
\[
\bar p_i(\cdot\mid h)=P(Z_i\in\cdot\mid h),
\]
and let \(s_i(\cdot\mid h)\) be any reference marginal distribution with the needed absolute continuity.

Then
\[
\begin{aligned}
I_P(g;Z_i\mid h)
={}&
\mathbb E_P\left[
\left.
\ln\frac{q_i(Z_i\mid g,h)}{s_i(Z_i\mid h)}
\right|h
\right]\\
&+\mathbb E_{P_{g\mid h}}
D_{\mathrm{KL}}\bigl(
p_i(\cdot\mid g,h)\,\|\,q_i(\cdot\mid g,h)
\bigr)\\
&-D_{\mathrm{KL}}\bigl(
\bar p_i(\cdot\mid h)\,\|\,s_i(\cdot\mid h)
\bigr).
\end{aligned}
\tag{7}
\]

Consequently, if the first term on the right, integrated over actual histories, is at most \(\bar I_{\mathrm{sym}}\) per stage, then
\[
\boxed{
I_P(g;\mathscr H_k)
\le
b_{\mathrm{bits}}\ln 2+k\bar I_{\mathrm{sym}}+\delta_0.
}
\tag{8}
\]

### Proof

The pointwise likelihood-ratio identity is
\[
\ln\frac{p_i(Z_i\mid g,h)}{\bar p_i(Z_i\mid h)}
=
\ln\frac{q_i(Z_i\mid g,h)}{s_i(Z_i\mid h)}
+
\ln\frac{p_i(Z_i\mid g,h)}{q_i(Z_i\mid g,h)}
-
\ln\frac{\bar p_i(Z_i\mid h)}{s_i(Z_i\mid h)}.
\]

Taking the actual conditional expectation proves (7).

The second term in (7), summed over stages and integrated over actual histories, is bounded by the full relative entropy in (6). This is the relative-entropy chain rule; the initial-history divergence and any remaining contributions are nonnegative.

The final term in (7) is nonpositive after the minus sign. Summing (7) and using the archive entropy bound proves (8). \(\square\)

### What must be added to the capsule

To use the original \(\delta_0\), one needs a transport statement such as
\[
P_{g,\mathscr H_k}=P_{T,Z}K,
\qquad
Q_{g,\mathscr H_k}=Q_{\mathrm{ref}}K
\]
for a common Markov kernel \(K\).

Then data processing gives (6).

However, the predictive distributions under the transported \(Q\) must be the ones used in (7). After conditioning on the archive, they need not remain the original product-channel rows.

In particular, a bound on mutual information **computed under \(Q_{\mathrm{ref}}\) alone** cannot simply be substituted for the actual expectation in (7).

### EXPLICIT_COUNTEREXAMPLE — Marginal information is insufficient

Let \(Z_1,Z_2\) be independent uniform bits and define
\[
g=Z_1\oplus Z_2.
\]

Then
\[
I(g;Z_1)=I(g;Z_2)=0,
\]
but
\[
I(g;Z_1,Z_2)=\ln 2.
\]

Take \(T\) independent of everything and \(Q_{\mathrm{ref}}=P_{T,Z}\). Then \(\delta_0=0\).

The supposedly missing information appears exactly in
\[
I(g;Z_2\mid Z_1)=\ln2.
\]

This is why conditioning on the full reachable history is essential.

---

For the remainder, define the valid information budget
\[
\boxed{
\mathcal B:=
b_{\mathrm{bits}}\ln 2+
k_{\mathrm{read}}\bar I_{\mathrm{sym}}
+\delta_{\mathrm{ref}},
}
\tag{9}
\]
where

- \(\delta_{\mathrm{ref}}=0\) under Theorem 1;
- \(\delta_{\mathrm{ref}}=\delta_0\) under the additional hypotheses of Theorem 2.

---

# Part II. PROVED_EXACT — Orbit and cone geometry

## 3. The essential missing statistical–geometric hypothesis

Target Lemma 1.1 does not specify how information about \(g\) changes the attainable response.

This is not a cosmetic omission.

An information bound concerns the joint distribution of \(g\) and the transcript. The conic loss concerns \(F(u)\). Without a mathematical relationship between those objects, neither Pinsker nor Fano can produce an information–geometry inequality.

Introduce a nuisance-indexed response
\[
F_g:U_{\mathrm{act}}\longrightarrow
\mathbb R^{m_{\mathrm{obj}}+m_{\mathrm{prot}}}.
\]

Assume a common baseline
\[
F_g(0)=F(0)
\qquad\text{for all }g.
\tag{10}
\]

The appropriate **Haar-neutrality hypothesis** is
\[
\boxed{
\int_{G_{\mathrm{sym}}}
\sum_{e\in O_r}
\bigl(F_{g,e}(u)-F_e(0)\bigr)\,d\mu_G(g)=0
}
\tag{11}
\]
for every admissible fixed edit \(u\) and every complete orbit \(O_r\).

The post-read edit must have the form
\[
u=\pi(\mathscr H_{k_{\mathrm{read}}})
\tag{12}
\]
with no additional nuisance-dependent side channel.

Equation (11) is the bridge between the symmetry and information parts of the problem.

It is **not** a consequence of invariant-map factorization alone. Invariance usually preserves the trivial representation; it does not automatically annihilate it.

There is also an important alternative interpretation:

> If the original \(F\) is a deterministic map independent of \(g\), and every fixed edit \(u\) is itself admissible as a nuisance-blind policy, then the stated blindness theorem already implies orbit-sum conservation for every \(u\). In that interpretation, post-read information cannot remove the obstruction at all.

The statistical version (10)–(12) is the nontrivial version in which an information-dependent relaxation is meaningful.

---

## 4. Exact mixed-orbit conic projection inequality

For each complete orbit write
\[
A_r:=O_r\cap E_{\mathrm{obj}},
\qquad
P_r:=O_r\cap E_{\mathrm{prot}}.
\]

Define its baseline deficit
\[
c_r:=
\sum_{e\in A_r}(b_{\mathrm{tgt},e}-F_e(0))
-
\sum_{e\in P_r}(\tau_{\mathrm{reg}}+F_e(0)).
\tag{13}
\]

Define the orbit displacement
\[
h_r(g,u):=
\sum_{e\in O_r}(F_{g,e}(u)-F_e(0)).
\tag{14}
\]

For the soft conic loss, put
\[
s_r:=
\left(
\sum_{e\in A_r}t_e^2+
\sum_{e\in P_r}(t_e^{\mathrm p})^2
\right)^{1/2}.
\tag{15}
\]

For hard safety, on orbits having at least one objective coordinate, put
\[
s_r^{\mathrm{hard}}:=
\left(\sum_{e\in A_r}t_e^2\right)^{1/2}.
\tag{16}
\]

### Theorem 3 — Sharp Euclidean orbit floor

For each purely objective orbit,
\[
\boxed{
\ell_{F_g}^{\mathcal K}(u;b_{\mathrm{tgt}})
\ge
\frac{|c_r-h_r(g,u)|}{s_r}.
}
\tag{17}
\]

For each mixed objective-protected orbit,
\[
\boxed{
\ell_{F_g}^{\mathcal K}(u;b_{\mathrm{tgt}})
\ge
\frac{[c_r-h_r(g,u)]_+}{s_r}.
}
\tag{18}
\]

If the edit satisfies hard safety,
\[
F_{g,\mathrm{prot}}(u)
\ge-\tau_{\mathrm{reg}}\mathbf1,
\tag{19}
\]
then the stronger inequality holds:
\[
\boxed{
\ell_{F_g}^{\mathcal K}(u;b_{\mathrm{tgt}})
\ge
\frac{[c_r-h_r(g,u)]_+}{s_r^{\mathrm{hard}}}.
}
\tag{20}
\]

Moreover, because the complete orbits are disjoint, these inequalities aggregate in quadrature.

For instance, under hard safety,
\[
\boxed{
\begin{aligned}
\ell_{F_g}^{\mathcal K}(u;b_{\mathrm{tgt}})^2
\ge{}&
\sum_{r:P_r=\varnothing}
\frac{(c_r-h_r(g,u))^2}{s_r^2}\\
&+
\sum_{r:A_r\ne\varnothing,\ P_r\ne\varnothing}
\frac{[c_r-h_r(g,u)]_+^2}
{(s_r^{\mathrm{hard}})^2}.
\end{aligned}
}
\tag{21}
\]

The analogous soft-penalty inequality uses \(s_r\) throughout and can also include protected-only orbits.

### Proof

For each objective coordinate, define
\[
y_e=\frac{b_{\mathrm{tgt},e}-F_{g,e}(u)}{t_e}.
\]

For each protected coordinate, define
\[
y_e=
\frac{[-\tau_{\mathrm{reg}}-F_{g,e}(u)]_+}
{t_e^{\mathrm p}}.
\]

The Euclidean projection onto the product target set gives
\[
\ell_{F_g}^{\mathcal K}(u;b_{\mathrm{tgt}})^2
=\sum_e y_e^2.
\tag{22}
\]

On a purely objective orbit,
\[
c_r-h_r(g,u)=\sum_{e\in O_r}t_e y_e.
\]

Cauchy–Schwarz yields
\[
|c_r-h_r(g,u)|
\le s_r\left(\sum_{e\in O_r}y_e^2\right)^{1/2}.
\]

This proves (17).

On a mixed orbit,
\[
\begin{aligned}
c_r-h_r(g,u)
&=
\sum_{e\in A_r}(b_{\mathrm{tgt},e}-F_{g,e}(u))\\
&\quad+
\sum_{e\in P_r}(-\tau_{\mathrm{reg}}-F_{g,e}(u))\\
&\le
\sum_{e\in A_r}t_e y_e
+\sum_{e\in P_r}t_e^{\mathrm p} y_e.
\end{aligned}
\]

Taking positive parts and applying Cauchy–Schwarz proves (18).

Under (19), every protected summand in the second line is nonpositive. Therefore
\[
c_r-h_r(g,u)\le\sum_{e\in A_r}t_e y_e.
\]

Another application of Cauchy–Schwarz proves (20).

Squaring the orbit-local inequalities and summing over disjoint orbits gives (21). \(\square\)

### Sharpness

These are exact distances for the relaxation in which the only response constraints are the specified orbit sums and, where applicable, hard safety.

For example, on a mixed orbit with positive deficit \(d=c_r-h_r(g,u)>0\), the soft optimum distributes the unwhitened deficits proportion
