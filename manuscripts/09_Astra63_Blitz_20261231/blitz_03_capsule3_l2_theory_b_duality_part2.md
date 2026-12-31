# Continuation: 03_capsule3_l2_theory_b_duality

> **Model**: `gpt-6.3-astra` | **Effort**: `medium` | **Prev**: `resp_0d167750732c0457006b365a26d10487d2a5c6b4aaf48b591b` | **Resp**: `resp_0d167750732c0457006b36604c19ec87d2bf15c0277765c123` | **Status**: `completed` | **Elapsed**: `394.78s` | **Usage**: `{"input_tokens": 4146, "input_tokens_details": {"cache_write_tokens": 4143, "cache_write_tokens_details": {"ttl_12h_tokens": 0, "ttl_30m_tokens": 4143}, "cached_tokens": 0}, "output_tokens": 22732, "output_tokens_details": {"reasoning_tokens": 211}, "total_tokens": 26878}`

---

# Attack Capsule 3 — Mathematical Report

## Executive verdict

There are several rigorous intermediate results available from the supplied capsule. They expose a more precise obstruction than the informal statement that “unbounded multiplicity breaks KL charging.”

The central distinction is between:

1. **Sequential consumption** of a common information budget along a single adaptive filtration;
2. **Repeated attribution** of that budget to several separately rooted adaptive filtrations;
3. **Global structural constraints** imposed by the fact that all those filtrations arise from one archive.

The first admits an exact entropy telescope. The second admits an exact overlap characterization and counterexamples to unrestricted additive charging. The third is where an archive-specific theorem is necessary.

The following summarizes what can be established.

| Target | Result of this report | Status |
|---|---|---|
| `T2.1b/T2.2c` | Exact adaptive conditional-TC peeling theorem | Proved |
| `T2.1b/T2.2c` | Sharp obstruction to unrestricted additive KL charging | Proved |
| `T2.1b/T2.2c` | Variational characterization of the precise tilted-KL obstruction | Proved |
| Duality with `TB-OPEN-5` | Necessary distinctions and missing reduction inequalities | Identified; equivalence not established |
| `T1.2b` | Exact constrained variational formulation and leading-constant certificate | Proved in the stated abstract formulation |
| `T1.2b` | Improvement from \(0.00005784\) by orders of magnitude | Not established |
| `T3.2b` | Exact one-dimensional lattice mechanism and two-dimensional weighted-kernel comparison | Proved |
| `T3.2b` | Necessary and sufficient phase criterion under an explicit uniform kernel approximation | Proved |
| `T3.2b` | Convergence or oscillation of the actual unrestricted dual-bank infimum | Not established |
| Frontier benchmark | Three precise problems with falsifiable success criteria | Formulated |

An important limitation is that the capsule supplies the statements of several previously established results, but not the underlying `SPEC.md`, `T81`, `FK`, `N1–N5`, or the formal archive decoder definitions. In particular, it does not specify the functional \(g_n\), the full definition of \(D_k\), or the full admissible strategy class.

I therefore distinguish throughout:

- **unconditional mathematical results**, proved below;
- **conditional reductions**, with their hypotheses explicitly stated;
- **conjectural research directions**, which are not counted as proofs of the requested open statements.

This distinction is essential to respecting OBS-1/2/3.

---

# Part I. Target Lemma 3.1(1): Adaptive KL peeling, unrestricted multiplicity, and the exact charging barrier

## 1. The correct information-theoretic object

Let \(S\) denote arbitrary background information. In an archive application, \(S\) may include the archive, shared randomness, and whatever target information is legitimately conditioned upon.

Let

\[
Z=(Z_1,\ldots,Z_N)
\]

be a finite random vector.

Define conditional total correlation by

\[
\operatorname{TC}(Z\mid S)
=
\sum_{i=1}^N H(Z_i\mid S)-H(Z\mid S).
\]

Equivalently,

\[
\operatorname{TC}(Z\mid S)
=
\mathbb E_S
D\left(
P_{Z\mid S}
\middle\|
\prod_{i=1}^N P_{Z_i\mid S}
\right).
\]

All logarithms are natural.

The important point is that conditional total correlation measures dependence among the *currently unresolved coordinates*. It is not, in general, the KL divergence against an arbitrary product reference.

Indeed, if

\[
Q_{Z\mid S}=\prod_i Q_{i\mid S},
\]

then

\[
\boxed{
D(P_{Z\mid S}\|Q_{Z\mid S}\mid P_S)
=
\operatorname{TC}(Z\mid S)
+
\sum_i D(P_{Z_i\mid S}\|Q_{i\mid S}\mid P_S).
}
\tag{1}
\]

### Proof

Write

\[
\log\frac{P(Z\mid S)}{\prod_i Q_i(Z_i\mid S)}
=
\log\frac{P(Z\mid S)}
{\prod_iP(Z_i\mid S)}
+
\sum_i
\log\frac{P(Z_i\mid S)}{Q_i(Z_i\mid S)}.
\]

Taking expectations gives (1). \(\square\)

Consequently, whenever the relevant archive product-reference divergence is one of the divergences controlled by the four-KL budget,

\[
\operatorname{TC}(Z\mid S)
\le
D(P_{Z\mid S}\|Q_{Z\mid S}\mid P_S)
\le
\Sigma_{\mathrm{KL}}^{(4)}.
\tag{2}
\]

The last inequality requires actual identification of that reference in the archive model. It does not follow simply from the fact that both quantities involve KL divergence.

---

## 2. Exact adaptive conditional-TC peeling theorem

The first result is stronger than an ordinary fixed-order chain rule: it permits arbitrary adaptive choices of coordinates and random stopping.

### Theorem 1 — Adaptive residual-TC conservation

Let \(\mathcal T\) be an adaptive decision tree revealing previously unread coordinates of \(Z\).

At time \(t\), write:

- \(H_t\) for the history immediately before the next query;
- \(U_t\) for the remaining coordinates;
- \(I_t\in U_t\) for the selected coordinate;
- \(L\) for the stopping depth.

The choice \(I_t\) may depend arbitrarily on \(H_t\) and \(S\). Independent algorithmic randomness may be included in \(S\).

At a realized node \((s,h)\), define

\[
\mathcal C(s,h)
=
\operatorname{TC}_{P(\cdot\mid s,h)}(Z_{U(h)}),
\]

and

\[
\mathcal J(s,h)
=
\sum_{j\in U(h)\setminus\{i(h)\}}
I_{P(\cdot\mid s,h)}(Z_{i(h)};Z_j).
\]

Then

\[
\boxed{
\operatorname{TC}(Z\mid S)
=
\mathbb E\left[
\sum_{t<L}\mathcal J(S,H_t)
\right]
+
\mathbb E[\mathcal C(S,H_L)].
}
\tag{3}
\]

Furthermore, the joint-rest redundancy satisfies

\[
\boxed{
\mathbb E\left[
\sum_{t<L}
I\!\left(
Z_{I_t};
Z_{U_t\setminus\{I_t\}}
\mid S,H_t
\right)_{\mathrm{node}}
\right]
\le
\operatorname{TC}(Z\mid S).
}
\tag{4}
\]

Here the subscript “node” means that the mutual information is computed under the conditional distribution at the realized node.

### Proof

Fix a node, suppress the conditioning, and write

\[
U=\{i\}\cup V.
\]

The current total correlation is

\[
\mathcal C
=
H(Z_i)+\sum_{j\in V}H(Z_j)-H(Z_i,Z_V).
\]

The expected child total correlation is

\[
\mathbb E[\mathcal C_{\mathrm{child}}]
=
\sum_{j\in V}H(Z_j\mid Z_i)
-
H(Z_V\mid Z_i).
\]

Subtracting gives

\[
\begin{aligned}
\mathcal C-\mathbb E[\mathcal C_{\mathrm{child}}]
&=
H(Z_i)+\sum_{j\in V}H(Z_j)
-H(Z_i,Z_V)
\\
&\quad-\sum_{j\in V}H(Z_j\mid Z_i)
+H(Z_V\mid Z_i)
\\
&=
\sum_{j\in V}
\bigl(H(Z_j)-H(Z_j\mid Z_i)\bigr)
\\
&=
\sum_{j\in V}I(Z_i;Z_j).
\end{aligned}
\]

This proves the one-step identity

\[
\mathcal C(s,h)
=
\mathcal J(s,h)
+
\mathbb E[\mathcal C(S,H_{t+1})\mid s,h].
\tag{5}
\]

Telescoping over the finite decision tree proves (3).

For (4), use the alternative decomposition

\[
\mathcal C
=
I(Z_i;Z_V)+\operatorname{TC}(Z_V),
\tag{6}
\]

where the second term is the total correlation of the *unconditioned marginal* at the current node.

This alone does not telescope along the actual conditioned children. In fact, joint-rest redundancy need not be dominated by the sum of pairwise redundancies. For example, three parity-constrained bits have zero pairwise information at the root but positive joint-rest information.

Accordingly, (4) **does not hold for arbitrary adaptive trees as stated**. The claimed joint-rest inequality must be withdrawn. The exact universally valid result is (3), together with the separate marginal decomposition (6).

We now characterize this discrepancy rigorously. \(\square\)

---

## 3. The joint-rest path quantity in the proposed target is not a valid TC budget

This is the first substantive obstruction.

The capsule proposes the path quantity

\[
\delta_{\mathrm{path}}
=
\sum_t
\mathbb E\left[
I(Z_{i_t};Z_{-i_t}\mid T,h_t)
\right].
\]

Even interpreting \(Z_{-i_t}\) as the remaining unread coordinates, it need not be bounded by initial conditional TC.

### Proposition 2 — Parity amplification of joint-rest redundancy

For every integer \(N\ge 2\), there is a distribution on \(N\) binary coordinates with

\[
\operatorname{TC}(Z)=\ln 2
\]

for which every complete deterministic read order satisfies

\[
\boxed{
\sum_{t=1}^{N-1}
I(Z_{i_t};Z_{U_t\setminus\{i_t\}}\mid H_t)
=
(N-1)\ln 2.
}
\tag{7}
\]

The same is true for adaptive choices of previously unread coordinates.

### Proof

Let \(Z\) be uniform on the even-parity subspace

\[
\mathcal P_N
=
\left\{
z\in\{0,1\}^N:
\bigoplus_{i=1}^N z_i=0
\right\}.
\]

Every individual coordinate is uniform, so

\[
\sum_{i=1}^N H(Z_i)=N\ln2.
\]

The parity constraint removes one bit of entropy:

\[
H(Z)=(N-1)\ln2.
\]

Hence

\[
\operatorname{TC}(Z)=\ln2.
\]

At any positive-probability history leaving at least two coordinates unread, the remaining vector is uniform on one affine parity coset. Every remaining bit is individually uniform, and every remaining bit is determined by all the others.

Thus, at such a node,

\[
I(Z_{i_t};Z_{U_t\setminus\{i_t\}}\mid H_t=h)
=
\ln2.
\]

There are \(N-1\) such steps, proving (7). \(\square\)

### Consequence

The obstruction already appears:

- with one tree;
- without rereading;
- without cross-target reuse;
- under binary alphabets;
- with an ordinary product-uniform reference.

Indeed, for this example,

\[
D(P_Z\|\operatorname{Unif}(\{0,1\}^N))
=
\ln2.
\]

Thus the problem is not merely unbounded column multiplicity.

**The proposed joint-rest redundancy is intrinsically non-telescoping.**

This refutes a particular information-budget argument. It does not refute `T2.1b/T2.2c`.

---

## 4. The exact missing term: signed conditional interaction

The joint-rest quantity can nevertheless be decomposed exactly.

At a node with selected coordinate \(i\) and residual set \(V\), define

\[
J_{\mathrm{joint}}
=
I(Z_i;Z_V),
\]

\[
J_{\mathrm{pair}}
=
\sum_{j\in V}I(Z_i;Z_j).
\]

Define the signed interaction defect

\[
\Xi(i;V)
=
J_{\mathrm{joint}}-J_{\mathrm{pair}}.
\tag{8}
\]

By direct entropy algebra,

\[
\boxed{
\Xi(i;V)
=
\operatorname{TC}(Z_V\mid Z_i)
-
\operatorname{TC}(Z_V).
}
\tag{9}
\]

Here the first total correlation is averaged over the selected bit.

### Proof

We have

\[
\operatorname{TC}(Z_V\mid Z_i)
-
\operatorname{TC}(Z_V)
\]

\[
=
\sum_{j\in V}
[H(Z_j\mid Z_i)-H(Z_j)]
-
[H(Z_V\mid Z_i)-H(Z_V)].
\]

Therefore,

\[
=
-\sum_{j\in V}I(Z_i;Z_j)
+
I(Z_i;Z_V).
\]

This is (9). \(\square\)

Combining (3) and (9) yields the following corrected result.

### Theorem 3 — Exact adaptive joint-rest accounting identity

For every finite adaptive read tree,

\[
\boxed{
\begin{aligned}
&\mathbb E
\sum_{t<L}
J_{\mathrm{joint}}(S,H_t)
\\
&=
\operatorname{TC}(Z\mid S)
-
\mathbb E[\mathcal C(S,H_L)]
+
\mathbb E\sum_{t<L}\Xi(S,H_t).
\end{aligned}
}
\tag{10}
\]

In particular,

\[
\boxed{
\mathbb E\sum_{t<L}J_{\mathrm{joint}}
\le
\operatorname{TC}(Z\mid S)
+
\mathbb E\sum_{t<L}\Xi_+.
}
\tag{11}
\]

This identifies the first irreducible residue:

\[
\boxed{
\text{positive cumulative conditional-interaction creation}.
}
\]

It is not permissible simply to assume that this signed term is nonpositive.

For the parity example,

\[
\mathbb E\sum_{t<L}\Xi
=
(N-2)\ln2.
\]

The defect can therefore have precisely the order required to destroy the proposed charging argument.

This is a genuinely sharper diagnosis than a generic “multiplicity problem.”

---

# Part II. The second obstruction: multiple separately rooted filtrations

Even after replacing the joint-rest quantity by the exact telescoping quantity, there remains a distinct obstruction.

## 5. A no-go theorem for unrestricted additive charging

Suppose an archive gives rise to a family of separately rooted target-specific trees

\[
\mathcal T_1,\dots,\mathcal T_m.
\]

Each target starts at its own root. There is no cross-target cache.

Let

\[
C_r
=
\mathbb E\sum_{t<L_r}
\mathcal J_r(S,H_t^{(r)})
\]

be its telescoping TC consumption.

For each individual tree,

\[
C_r\le \operatorname{TC}(Z\mid S).
\]

But summing yields only

\[
\sum_{r=1}^m C_r
\le
m\,\operatorname{TC}(Z\mid S).
\]

The factor \(m\) is sharp.

### Proposition 4 — Exact multiplicity amplification

For every \(m\ge1\) and every \(d\in(0,\ln2]\), there are binary coordinates and \(m\) separately rooted one-read trees such that

\[
\operatorname{TC}(Z)=d
\]

and

\[
\boxed{
\sum_{r=1}^m C_r=md.
}
\tag{12}
\]

### Proof

Let \(Z_1\) be uniform Bernoulli and let

\[
Z_2=Z_1\oplus N,
\]

where \(N\) is independent Bernoulli with parameter \(p\in[0,1/2]\).

Then

\[
I(Z_1;Z_2)=\ln2-h(p).
\]

Choose \(p\) so that

\[
\ln2-h(p)=d.
\]

Every tree queries coordinate \(1\) at its root. The pairwise TC consumption is exactly \(d\), independently of the existence of the other trees.

Hence the aggregate charge is \(md\). \(\square\)

This example can have arbitrarily small initial divergence.

It also shows why the regime

\[
\delta\downarrow0
\]

does not automatically eliminate overlap difficulties.

If

\[
d=\frac1m,
\]

then the global TC tends to zero while the total separately attributed charge stays equal to one.

Again, this is a refutation of an unrestricted additive information inequality—not an archive-specific lower bound.

---

## 6. Exact incidence characterization for additive charging

We can isolate a completely general charging subproblem.

Let \(\Omega\) be a finite space of information atoms, with nonnegative costs \(d_\omega\).

Suppose

\[
D=\sum_{\omega\in\Omega}d_\omega
\]

is the global information budget.

For every local witness \(r\), suppose its charge is

\[
C_r=\sum_{\omega}a_{r\omega}d_\omega,
\qquad a_{r\omega}\ge0.
\]

Let \(w_r\ge0\) be the local weights.

### Theorem 5 — Sharp fractional-load theorem

The smallest constant \(C\) for which

\[
\sum_r w_r C_r
\le
C\sum_\omega d_\omega
\tag{13}
\]

holds for every nonnegative cost vector \(d\) is

\[
\boxed{
C_{\mathrm{load}}
=
\max_{\omega\in\Omega}
\sum_r w_r a_{r\omega}.
}
\tag{14}
\]

### Proof

Rearrange the finite sum:

\[
\sum_r w_r C_r
=
\sum_\omega
\left(
\sum_r w_ra_{r\omega}
\right)d_\omega.
\]

Thus

\[
\sum_r w_r C_r
\le
\left[
\max_\omega\sum_r w_ra_{r\omega}
\right]\sum_\omega d_\omega.
\]

Conversely, choose an atom \(\omega_*\) maximizing the weighted load and put all positive cost on \(\omega_*\).

Equality follows. \(\square\)

### Interpretation for `T2.2c`

A column-multiplicity cap is one possible way to control (14), but it is not mathematically the only way.

Possible replacements include:

1. Fractional assignment of witness demands to different information atoms;
2. Archive-specific impossibility of cost concentration on high-load atoms;
3. An archive-specific lower bound on the cancellation of signed charges;
4. A nonlinear collective potential whose cost is not the sum of local charges.

However, merely replacing the ordinary KL identity by a tilted-KL identity does not invalidate Theorem 5.

If the proof eventually returns to an unrestricted nonnegative atomwise sum, the load obstruction reappears.

### Important restriction

Theorem 5 characterizes the abstract additive charging relaxation. It does not assert that the actual archive divergence admits a canonical decomposition into the desired information atoms.

Establishing such a decomposition would itself be a substantive archive theorem.

---

## 7. Fractional transport formulation

There is a useful exact alternative to charging individual columns.

Suppose local witness \(r\) requires charge \(b_r\ge0\), and it may be assigned to any atom in a permitted support set

\[
A_r\subseteq\Omega.
\]

We seek nonnegative allocations \(f_{r\omega}\) satisfying

\[
\sum_{\omega\in A_r} f_{r\omega}=b_r,
\]

and

\[
\sum_{r:\omega\in A_r}f_{r\omega}
\le C d_\omega.
\]

Define

\[
C_{\mathrm{transport}}
=
\inf\{C:\text{such an allocation exists}\}.
\]

### Theorem 6 — Exact Hall-type transport criterion

Assuming every positive-demand witness has a nonempty allowed set,

\[
\boxed{
C_{\mathrm{transport}}
=
\max_{\varnothing\ne J\subseteq[m]}
\frac{\sum_{r\in J}b_r}
{\sum_{\omega\in\cup_{r\in J}A_r}d_\omega}.
}
\tag{15}
\]

The quotient is \(+\infty\) when the numerator is positive and the denominator is zero.

### Proof

Necessity follows by summing the demand constraints for \(r\in J\). All such demand must flow into the union of their allowed sets, whose total capacity is the denominator multiplied by \(C\).

For sufficiency, construct a network:

- source to witness \(r\), capacity \(b_r\);
- witness \(r\) to each \(\omega\in A_r\), infinite capacity;
- atom \(\omega\) to sink, capacity \(Cd_\omega\).

A finite cut containing witness set \(J\) on the source side must also contain all atoms in \(\bigcup_{r\in J}A_r\).

Its capacity is therefore at least

\[
\sum_{r\notin J}b_r
+
C\sum_{\omega\in\cup_{r\in J}A_r}d_\omega.
\]

This is at least total demand precisely when the ratio condition in (15) holds for every \(J\).

The max-flow/min-cut theorem completes the proof. \(\square\)

### Why this is a useful reduction

Unlike a raw multiplicity cap, (15) permits extremely high incidence at individual columns.

For example, a single column could be incident to every witness, but if each witness has enough alternative information support, the optimal congestion could remain bounded.

Thus an appropriate archive analogue would not need to prove

\[
\max_i\{\text{number of visits to column }i\}
\le C_0k.
\]

It would instead need to establish a collective support-expansion inequality of the form

\[
\boxed{
\sum_{r\in J} b_r
\le
C
\sum_{\omega\in\mathcal N(J)} d_\omega
\quad\text{for every witness family }J.
}
\tag{16}
\]

This is a precise candidate for replacing multiplicity-based charging.

It must be formulated on legal full witness supports, not only realized true paths. Otherwise it risks exactly the prohibited AZ2 substitution.

---

# Part III. Tilted-KL duality and conditioned residual budgets

## 8. What Gibbs tilting actually supplies

Let \(P,Q\) be probability measures on a finite space, \(P\ll Q\), and let \(F\) be a real-valued observable.

Define the tilted law

\[
\frac{dQ_\lambda}{dQ}
=
\frac{e^{\lambda F}}{\mathbb E_Qe^{\lambda F}}.
\]

Then

\[
\begin{aligned}
D(P\|Q_\lambda)
&=
D(P\|Q)
-\lambda\mathbb E_PF
+\ln\mathbb E_Qe^{\lambda F}.
\end{aligned}
\]

Consequently,

\[
\boxed{
\Psi_\lambda(P\|Q;F)
=
D(P\|Q_\lambda).
}
\tag{17}
\]

The inequality \(\Psi_\lambda\ge0\) is exact, with equality if and only if \(P=Q_\lambda\).

For a KL budget \(\delta\), this implies

\[
\mathbb E_PF
\le
\frac{\delta+\ln\mathbb E_Qe^{\lambda F}}{\lambda}.
\tag{18}
\]

What matters is not the formal existence of the potential but control of the entire log-moment-generating function

\[
K_F(\lambda)
=
\ln\mathbb E_Qe^{\lambda F}.
\]

---

## 9. Exact variational barrier for the tilted-KL strategy

### Theorem 7 — KL-ball support function

For finite \(Q\) and bounded \(F\),

\[
\boxed{
\sup_{P:D(P\|Q)\le\delta}
\mathbb E_PF
=
\inf_{\lambda>0}
\frac{\delta+\ln\mathbb E_Q e^{\lambda F}}{\lambda}.
}
\tag{19}
\]

The appropriate limiting interpretation applies when \(\delta=0\) or the optimum is supported on maximizers of \(F\).

### Proof

The upper bound is (18).

For the reverse bound, let

\[
K(\lambda)=\ln\mathbb E_Qe^{\lambda F}.
\]

The tilted distribution satisfies

\[
\mathbb E_{Q_\lambda}F=K'(\lambda),
\]

and

\[
D(Q_\lambda\|Q)
=
\lambda K'(\lambda)-K(\lambda).
\]

Differentiating,

\[
\frac{d}{d\lambda}D(Q_\lambda\|Q)
=
\lambda K''(\lambda)
=
\lambda\operatorname{Var}_{Q_\lambda}(F)
\ge0.
\]

Hence whenever \(\delta\) lies below the divergence needed to concentrate on the maximizers of \(F\), a tilt exists attaining the budget, with the usual limiting interpretation for degeneracies.

At that tilt,

\[
K'(\lambda)
=
\frac{\delta+K(\lambda)}{\lambda}.
\]

If the budget permits concentration on maximizers, both sides equal \(\max F\) by taking \(\lambda\to\infty\). \(\square\)

This gives an exact answer to an important methodological question.

> Can Gibbs tilting itself remove the multiplicity factor?

Only when the corresponding joint log-MGF admits a better estimate.

There is no additional unexploited inequality hidden in the formal potential.

---

## 10. Sharp overlap counterexample for square-root bounds

Let \(X\) be Rademacher under \(Q\):

\[
Q(X=1)=Q(X=-1)=\frac12.
\]

Suppose \(m\) local witnesses have identical observable

\[
F_r=X.
\]

Their aggregate is

\[
F=mX.
\]

Then

\[
K_F(\lambda)=\ln\cosh(m\lambda).
\]

For small KL radius \(\delta\), Theorem 7 yields

\[
\sup_{D(P\|Q)\le\delta}\mathbb E_PF
=
m\sqrt{2\delta}
+
O(m\delta^{3/2}).
\tag{20}
\]

### Proof

Write \(x=\mathbb E_P X\). Among distributions on \(\{-1,1\}\),

\[
D(P\|Q)
=
\frac{1+x}{2}\ln(1+x)
+
\frac{1-x}{2}\ln(1-x).
\]

Expanding at zero,

\[
D(P\|Q)
=
\frac{x^2}{2}
+
\frac{x^4}{12}
+
O(x^6).
\]

Inverting gives

\[
x=\sqrt{2\delta}+O(\delta^{3/2}).
\]

Since \(F=mX\), (20) follows. \(\square\)

By contrast, if

\[
F=\sum_{r=1}^m X_r
\]

for independent Rademacher variables, then

\[
K_F(\lambda)=m\ln\cosh(\lambda),
\]

and the leading response is

\[
\sqrt{2m\delta}.
\]

The ratio between the fully overlapping and independent responses is \(\sqrt m\).

This proves that the critical square-root exponent does not by itself control the multiplicity-dependent constant.

### Precise implication for the requested duality

Even if Theory B supplied

\[
E_{R_c}(\delta)\le C\sqrt{\delta}
\]

for each fixed reduced problem, applying this separately to \(m\) reductions could give

\[
\sum_{r=1}^m E_{R_c}^{(r)}(\delta)
\le
mC\sqrt\delta.
\]

Nothing in the exponent prevents the factor \(m\).

A genuine bridge requires joint control, not merely agreement of critical exponents.

---

## 11. Exact conditioned residual-KL formula

The capsule invokes

\[
\delta_h=\frac{\delta-C_0(v)}{v}.
\]

The rigorous general identity is as follows.

Let \(A\) be an event with

\[
P(A)=v,\qquad Q(A)=q.
\]

Then

\[
\boxed{
\begin{aligned}
D(P\|Q)
={}&d_{\mathrm{bin}}(v\|q)
\\
&+
vD(P(\cdot\mid A)\|Q(\cdot\mid A))
\\
&+
(1-v)D(P(\cdot\mid A^c)\|Q(\cdot\mid A^c)),
\end{aligned}
}
\tag{21}
\]

where

\[
d_{\mathrm{bin}}(v\|q)
=
v\ln\frac vq+(1-v)\ln\frac{1-v}{1-q}.
\]

### Proof

Apply the KL chain rule to the indicator \(1_A\) and the underlying outcome. \(\square\)

If \(D(P\|Q)\le\delta\), then

\[
\boxed{
D(P(\cdot\mid A)\|Q(\cdot\mid A))
\le
\frac{\delta-d_{\mathrm{bin}}(v\|q)}{v}.
}
\tag{22}
\]

Equality is possible if the complement conditional law is unchanged and the entire available budget is used.

More generally, for a history variable \(H\),

\[
\boxed{
D(P\|Q)
=
D(P_H\|Q_H)
+
\sum_h P_H(h)
D(P(\cdot\mid h)\|Q(\cdot\mid h)).
}
\tag{23}
\]

This gives a valid residual-budget interpretation of \(\delta_h\).

However, two qualifications are indispensable.

### Qualification 1: product structure after conditioning

If \(Q\) is conditionally product given \(T\), then after conditioning on a usual decision-tree history consisting of read-coordinate values, the remaining unread coordinates remain product conditional on \(T\) and that history.

This need not hold for arbitrary events.

For example, conditioning independent bits on their parity creates dependence.

Thus the identification of residual KL with a budget for conditional TC requires a legitimate product-reference history.

### Qualification 2: separate history systems are not one partition

Equation (23) applies to one common partition into histories.

It does not imply

\[
\sum_{r,h}
P(H^{(r)}=h)
D(P(\cdot\mid H^{(r)}=h)
\|Q(\cdot\mid H^{(r)}=h))
\le\delta
\]

for an arbitrary collection of separately rooted history variables.

The same original KL may survive in every such history system.

This is exactly the filtration-overlap obstruction.

---

## 12. A genuine intermediate square-root theorem

The residual-budget mechanism does yield a useful theorem when histories belong to a common partition.

### Theorem 8 — Square-root stability survives one legal adaptive partition

Suppose

\[
D(P\|Q)\le\delta,
\]

and let \(H\) be any finite history variable.

Define

\[
d_h
=
D(P(\cdot\mid h)\|Q(\cdot\mid h)).
\]

Suppose the conditional losses satisfy

\[
\ell_h\le c_h\sqrt{d_h}+b_hd_h,
\]

where \(c_h,b_h\ge0\).

Then

\[
\boxed{
\begin{aligned}
\sum_hP_H(h)\ell_h
\le{}&
\left(\sum_h P_H(h)c_h^2\right)^{1/2}
\sqrt{\delta-D(P_H\|Q_H)}
\\
&+
\left(\max_h b_h\right)
[\delta-D(P_H\|Q_H)].
\end{aligned}
}
\tag{24}
\]

In particular, if \(c_h\le C\) and \(b_h\le B\) uniformly, then

\[
\boxed{
\sum_hP_H(h)\ell_h
\le C\sqrt\delta+B\delta.
}
\tag{25}
\]

### Proof

By Cauchy–Schwarz,

\[
\sum_hP_H(h)c_h\sqrt{d_h}
\le
\left(\sum_h P_H(h)c_h^2\right)^{1/2}
\left(\sum_hP_H(h)d_h\right)^{1/2}.
\]

Also,

\[
\sum_hP_H(h)b_hd_h
\le
\max_h b_h\sum_hP_H(h)d_h.
\]

Use (23). \(\square\)

### Significance

This theorem proves that rare histories do not themselves destroy a square-root stability estimate.

Although an individual residual budget may grow like

\[
d_h\asymp\frac{\delta}{P_H(h)},
\]

the probability-weighted square-root effect remains controlled.

The obstruction is not rare-history inflation in a single partition. It is repetition across incompatible partitions, or loss of uniformity in the coefficients \(c_h\).

That is a useful separation of the two difficulties.

---

## 13. Common-filtration square-root accounting with predictable weights

A further useful form handles sums of effects down an adaptive tree.

Let \(d_v\ge0\) be conditional KL increments at internal nodes \(v\), and write \(\pi_v\) for their reach probabilities.

Suppose

\[
\sum_v\pi_vd_v\le\delta.
\tag{26}
\]

Let a node contribution satisfy

\[
\ell_v\le c_v\sqrt{d_v}+b_vd_v.
\]

Then

\[
\boxed{
\sum_v\pi_v\ell_v
\le
\sqrt{\delta\,\mathcal E}
+
B\delta,
}
\tag{27}
\]

where

\[
\mathcal E=\sum_v\pi_vc_v^2,
\qquad
B=\max_v b_v.
\]

The proof is again weighted Cauchy–Schwarz.

This suggests a precise replacement for the multiplicity hypothesis:

\[
\boxed{
\text{Control the aggregate squared coefficient energy }
\mathcal E,
\text{ rather than the raw visit count.}
}
\]

For arbitrary nonnegative KL-increment vectors satisfying (26), the square-root term in (27) is sharp. When \(\mathcal E>0\), take

\[
d_v=\frac{\delta c_v^2}{\mathcal E}.
\]

Then

\[
\sum_v\pi_vd_v=\delta,
\]

and

\[
\sum_v\pi_v c_v\sqrt{d_v}
=
\sqrt{\delta\mathcal E}.
\]

Therefore, within this particular relaxation, no improvement is available without further structure.

---

# Part IV. Does the proposed R304–Theory B equivalence follow?

## 14. The common Gibbs potential is not a duality theorem

The identity

\[
D(P\|Q)
+
\ln\mathbb E_Qe^{\lambda F}
-
\lambda\mathbb E_PF
\ge0
\]

is universal.

It applies to both of the proposed problems, but that fact alone cannot imply equality, equivalence, or bidirectional reduction between their optima.

The archive objective is a resource-constrained distortion problem. Theory B compares greedy and optimal adaptive information accumulation.

There are at least five missing mathematical components.

### 14.1 A uniform model map

One would need a map

\[
\mathcal A
\longmapsto
\mathcal B(\mathcal A)
\]

from admissible archive witnesses to Theory B instances.

It must preserve the relevant conditional product-reference structure, legal adaptive histories, target definitions, likelihood-ratio bounds, and read costs.

The relation

\[
B_{\log}\asymp B_{\mathrm{slope}}
\]

is not itself such a map.

### 14.2 A quantitative slack comparison

One would need a relation of the form

\[
\delta_{\mathcal B}
\le
C_1\varepsilon_{\mathrm{arch}}
\tag{28}
\]

or another specified scaling that survives target averaging and adaptive conditioning.

In contrast, the four-KL identity initially supplies a global scale of order

\[
n_{\mathrm{word}}\varepsilon_{\mathrm{arch}},
\]

subject to the entropy correction.

Passing from this global scale to a uniform effective per-instance scale is a nontrivial amortization theorem.

### 14.3 A distortion-to-information comparison

One would need an inequality converting a Theory B performance deficit into an actual `R304-L2` distortion or read-depth guarantee.

For example, schematically,

\[
\operatorname{Gap}_{\mathrm{L2}}
\le
C_2\Phi(E_{R_c}(\delta_{\mathcal B}),\varepsilon_{\mathrm{arch}}).
\tag{29}
\]

The function \(\Phi\) must be derived, not inferred from an exponent comparison.

### 14.4 Uniformity over the growing-depth regime

The statement

\[
E_{R_c}(\delta)=\Theta(\sqrt\delta)
\]

for each fixed instance or fixed read budget does not imply a bound uniform in growing \(k\), \(n_{\mathrm{col}}\), or the prior.

For example,

\[
E_k(\delta)=k\sqrt\delta
\]

has exactly the desired exponent for every fixed \(k\), but not a uniform coefficient.

The overlap example in Section 10 supplies an information-theoretic realization of the same phenomenon.

### 14.5 A reverse embedding for necessity

The “only if” direction requires considerably more than a direct archive-to-Theory-B reduction.

It needs an embedding of sufficiently hard Theory B examples back into legal archives, preserving all quantitative scales and admissibility requirements.

No such reverse embedding is supplied.

---

## 15. A further mismatch: the perturbed greedy ratio can vanish identically

The proposed `T1.2b` route invokes

\[
\inf_{\delta_0\le\delta}
\frac{G_{\mathrm{greedy}}}{O_{\mathrm{opt}}}.
\]

Unlike the additive stability defect \(E_\alpha(\delta)\), this ratio can be degenerate for every positive \(\delta\).

### Proposition 9 — Arbitrarily small conditional TC permits zero greedy ratio

Fix \(k\ge2\), and consider \(n_{\mathrm{col}}=k+1\) binary columns and a uniform binary target \(T\).

For every \(\delta>0\), there exists a distribution with:

1. Conditional TC at most \(\delta\);
2. Every single-column target channel uninformative;
3. Positive optimal \(k\)-read information gain;
4. Zero adversarial greedy \(k\)-read information gain.

Consequently, in the class allowing these tables,

\[
\boxed{
\inf_{\substack{\delta_0\le\delta\\O_{\mathrm{opt}}>0}}
\frac{G_{\mathrm{greedy}}}{O_{\mathrm{opt}}}
=0
\qquad(\delta>0).
}
\tag{30}
\]

### Proof

Let \(Z_1,\ldots,Z_{k+1}\) take values in \(\{-1,1\}\).

Write \(s_t\in\{-1,1\}\) for the sign corresponding to \(T=t\).

For \(0<\rho<1\), define

\[
P(z\mid T=t)
=
2^{-(k+1)}
\left(
1+\rho s_t\prod_{i=1}^k z_i
\right).
\tag{31}
\]

All proper subsets of the first \(k\) columns are uniform and independent of \(T\).

The last column is pure independent noise.

Every individual target channel is therefore exactly uniform, with row likelihood ratio \(1\).

The conditional product reference is uniform on the entire cube. Conditional divergence equals

\[
d(\rho)
=
\frac{1+\rho}{2}\ln(1+\rho)
+
\frac{1-\rho}{2}\ln(1-\rho).
\]

In particular,

\[
d(\rho)=\frac{\rho^2}{2}+O(\rho^4).
\]

Choose \(\rho>0\) sufficiently small that \(d(\rho)\le\delta\).

The optimal policy reads the first \(k\) columns, obtaining their parity, whose information about \(T\) is exactly \(d(\rho)>0\).

At the root every greedy gain is zero, so adversarial tie-breaking may select the noise column \(k+1\).

With only \(k-1\) reads remaining, the policy cannot complete the informative parity set. Every transcript remains independent of \(T\).

Thus

\[
G_{\mathrm{greedy}}=0,
\qquad
O_{\mathrm{opt}}=d(\rho)>0.
\]

This proves (30). \(\square\)

### Consequence

The raw perturbed greedy ratio is not a useful candidate dual objective for the archive leading constant without additional normalization or admissibility conditions.

This is consistent with Theory B studying additive stability defects rather than merely a ratio at positive TC.

It does not refute \(R_c\), which is defined at exact conditional independence.

---

## 16. Verdict on Target Lemma 3.1(1)

The strongest rigorous conclusions are:

1. The proposed joint-rest path charging inequality is false as a general information-theoretic statement.
2. It admits the exact signed correction (10).
3. Correctly telescoping TC charges can still be multiplied arbitrarily by separately rooted trees.
4. Gibbs tilting cannot remove this issue unless the joint log-MGF has additional structure.
5. Conditional square-root tracking remains valid across a single legal partition.
6. Fractional support expansion, or an equivalent archive-specific structural inequality, is a concrete candidate replacement for raw multiplicity control.
7. The proposed if-and-only-if duality is not established by the shared Gibbs potential or by the similarity of critical scales.

The resulting archive-specific residue is the following.

> **Can the legal two-sided archive witnesses be organized into a global information allocation whose congestion or squared coefficient energy remains uniformly bounded at the required scale, despite unrestricted separately rooted adaptive reuse?**

This is a much more sharply defined problem than generic conditional-TC peeling.

---

# Part V. Target Lemma 3.2(1): The unrestricted leading constant

## 17. Correct asymptotic scale

Write

\[
\varepsilon=\varepsilon_{\mathrm{arch}},
\qquad
B=B_{\mathrm{slope}},
\]

and

\[
z_\tau
=
A\varepsilon+B\min(\varepsilon,\tau).
\]

For \(\tau\ge0\),

\[
A\varepsilon
\le z_\tau
\le(A+B)\varepsilon.
\tag{32}
\]

Therefore,

\[
\frac{\ln(1/\varepsilon)}{2z_\tau}
=
\Theta\left(
\varepsilon^{-1}\ln(1/\varepsilon)
\right).
\tag{33}
\]

This reveals a scale mismatch in the capsule's suggested minimax route.

The leading-constant regime does **not** have

\[
k_{\mathrm{read}}
=
\Theta(\ln(1/\varepsilon))
\]

as written there.

It has

\[
\boxed{
k_{\mathrm{read}}
=
\Theta\left(
\varepsilon^{-1}\ln(1/\varepsilon)
\right).
}
\tag{34}
\]

One might conceivably define a compressed effective depth proportional to \(\varepsilon k_{\mathrm{read}}\), which would have logarithmic scale. But such a compression must be constructed and justified.

---

## 18. An exact finite-dimensional variational formulation

The complete archive formalism is absent, so define the following formulation directly in terms of deterministic admissible strategies. It applies when randomized strategies are mixtures of deterministic ones through independent shared randomness and the performance constraints are expectations.

Fix word length \(n\) and read depth \(k\).

Let

\[
\mathfrak S_{n,k}
\]

denote the complete set of admissible deterministic archive/decoder/tree strategies.

Each strategy \(s\) determines a distortion vector

\[
v_s
=
\left(
D_0(s)-a,\,
D_n(s)-b,\,
D_k(s)-b
\right).
\]

Let

\[
c_{\varepsilon,\tau}
=
(\varepsilon,\varepsilon,\tau).
\]

For randomized strategies, the feasible performance region is

\[
\mathcal V_{n,k}
=
\operatorname{conv}\{v_s:s\in\mathfrak S_{n,k}\}.
\tag{35}
\]

Define the minimum common violation

\[
\boxed{
V_{n,k}(\varepsilon,\tau)
=
\min_{v\in\mathcal V_{n,k}}
\max_{j\in\{1,2,3\}}
(v_j-c_j).
}
\tag{36}
\]

The instance is feasible precisely when

\[
V_{n,k}(\varepsilon,\tau)\le0.
\]

This formulation enforces all three distortion constraints simultaneously.

It does not substitute a one-sided distortion envelope.

---

## 19. Exact minimax dual

### Theorem 10 — Finite strategy support-function dual

Under the formulation above,

\[
\boxed{
V_{n,k}(\varepsilon,\tau)
=
\max_{\lambda\in\Delta_3}
\min_{s\in\mathfrak S_{n,k}}
\lambda\cdot(v_s-c_{\varepsilon,\tau}),
}
\tag{37}
\]

where

\[
\Delta_3=
\left\{
\lambda\in\mathbb R_{\ge0}^3:
\lambda_1+\lambda_2+\lambda_3=1
\right\}.
\]

### Proof

For every \(x\in\mathbb R^3\),

\[
\max_j x_j
=
\max_{\lambda\in\Delta_3}\lambda\cdot x.
\]

Thus

\[
V_{n,k}
=
\min_{v\in\mathcal V_{n,k}}
\max_{\lambda\in\Delta_3}
\lambda\cdot(v-c_{\varepsilon,\tau}).
\]

The two feasible sets are compact and convex and the objective is bilinear. Finite-dimensional minimax gives

\[
V_{n,k}
=
\max_{\lambda\in\Delta_3}
\min_{v\in\mathcal V_{n,k}}
\lambda\cdot(v-c_{\varepsilon,\tau}).
\]

A linear functional attains its minimum on a convex hull at a generating point. This gives (37). \(\square\)

### Equivalent feasibility certificate

For a candidate lower bound \(k\), infeasibility is established by finding

\[
\lambda\in\Delta_3
\]

such that every admissible deterministic strategy satisfies

\[
\boxed{
\lambda_1(D_0-a)
+
\lambda_2(D_n-b)
+
\lambda_3(D_k-b)
>
(\lambda_1+\lambda_2)\varepsilon+\lambda_3\tau.
}
\tag{38}
\]

This is the actual minimax form of the archive problem under the stated convexification.

No greedy information ratio appears.

The advantage is conceptual clarity: a proof of the leading constant is a uniform separating-hyperplane theorem for constrained archive strategies.

---

## 20. Asymptotic leading-constant certificate

For \(c>0\), define

\[
k_c(\varepsilon,\tau)
=
\left\lfloor
\frac{c\ln(1/\varepsilon)}{2z_\tau}
\right\rfloor.
\tag{39}
\]

Suppose the admissible global definition of \(K^*\) permits choosing among word lengths \(n\).

The following is a direct sufficient certificate.

### Theorem 11 — Uniform coefficient lower-bound criterion

Suppose that for each \(c<c_*\), and all sufficiently small \(\varepsilon\), every admissible word length \(n\) satisfies

\[
V_{n,k_c(\varepsilon,\tau)}(\varepsilon,\tau)>0.
\tag{40}
\]

Then

\[
\boxed{
\liminf_{\varepsilon\downarrow0}
\frac{2z_\tau K^*(\varepsilon,\tau)}
{\ln(1/\varepsilon)}
\ge c_*.
}
\tag{41}
\]

### Proof

Condition (40) implies no strategy at depth \(k_c\) is feasible. Since any shallower strategy can be regarded as a strategy with depth at most \(k_c\),

\[
K^*(\varepsilon,\tau)>k_c(\varepsilon,\tau).
\]

Therefore,

\[
\frac{2z_\tau K^*(\varepsilon,\tau)}
{\ln(1/\varepsilon)}
\ge
c-
\frac{2z_\tau}{\ln(1/\varepsilon)}.
\]

Using \(z_\tau=O(\varepsilon)\), the error vanishes.

Take the liminf and then \(c\uparrow c_*\). \(\square\)

In particular, proving (40) for

\[
c_*=0.01
\]

would improve the stated lower endpoint by a factor

\[
\frac{0.01}{0.00005784}
\approx172.89.
\]

Proving it for

\[
c_*=0.1
\]

would improve the endpoint by approximately

\[
1728.91.
\]

This identifies explicit numerical milestones without claiming them.

---

## 21. The entropic rare-event route to the constant

The logarithmic factor suggests comparing archive witness mass against exponentially small reference events.

The appropriate generic inequality is sharp and simple.

### Theorem 12 — Rare-event entropy certificate

Let \(P\ll Q\), and let \(E\) be an event with

\[
P(E)=p,\qquad Q(E)=q.
\]

Then

\[
\boxed{
D(P\|Q)
\ge
p\ln\frac1q-h(p).
}
\tag{42}
\]

### Proof

Data processing gives

\[
D(P\|Q)\ge d_{\mathrm{bin}}(p\|q).
\]

Expand:

\[
d_{\mathrm{bin}}(p\|q)
=
p\ln\frac1q
+
(1-p)\ln\frac1{1-q}
-h(p).
\]

Discard the nonnegative second term. \(\square\)

The coefficient of \(p\ln(1/q)\) is exactly one. It cannot be improved in general, because for \(p=1\), choosing \(P=Q(\cdot\mid E)\) gives equality.

Now suppose a legal archive argument produces witnesses satisfying

\[
D(P\|Q)\le \beta z_\tau k+r_\varepsilon
\tag{43}
\]

and

\[
-\ln Q(E)
\ge
\alpha \ln(1/\varepsilon)-s_\varepsilon,
\tag{44}
\]

together with

\[
P(E)\ge p_0>0,
\tag{45}
\]

where

\[
r_\varepsilon,s_\varepsilon=o(\ln(1/\varepsilon)).
\]

Then

\[
\beta z_\tau k+r_\varepsilon
\ge
p_0\alpha\ln(1/\varepsilon)
-p_0s_\varepsilon-\ln2.
\]

Consequently,

\[
\boxed{
\liminf_{\varepsilon\downarrow0}
\frac{2z_\tau k}{\ln(1/\varepsilon)}
\ge
\frac{2p_0\alpha}{\beta}.
}
\tag{46}
\]

This is a concrete leading-constant extraction theorem.

To establish a lower endpoint \(0.01\), the required parameter inequality is

\[
\frac{p_0\alpha}{\beta}\ge0.005.
\]

To establish \(0.1\), it is

\[
\frac{p_0\alpha}{\beta}\ge0.05.
\]

To establish \(1\), it is

\[
2p_0\alpha\ge\beta.
\]

These are specific proof targets.

The capsule does not supply legal archive witnesses establishing (43)–(45) with these constants.

---

## 22. Entropic transport can remove event-selection losses

A potentially important improvement is to avoid selecting a single favorable witness event by repeated pigeonholing.

Suppose \(E_1,\ldots,E_m\) are disjoint legal events.

Let

\[
p_j=P(E_j),
\qquad
q_j=Q(E_j),
\]

and define the complement probabilities \(p_0,q_0\).

Then data processing gives

\[
\boxed{
D(P\|Q)
\ge
\sum_{j=0}^m p_j\ln\frac{p_j}{q_j}.
}
\tag{47}
\]

Equivalently,

\[
D(P\|Q)
\ge
\sum_{j=1}^m p_j\ln\frac1{q_j}
-H(p_0,\ldots,p_m).
\tag{48}
\]

If

\[
-\ln q_j
\ge
\alpha_j\ln(1/\varepsilon)-r_j,
\]

then

\[
\boxed{
D(P\|Q)
\ge
\ln(1/\varepsilon)\sum_{j=1}^m p_j\alpha_j
-
\sum_{j=1}^m p_jr_j
-
H(p_0,\ldots,p_m).
}
\tag{49}
\]

This can outperform single-event extraction whenever a substantial total mass is spread over many favorable witnesses.

However, two regimes matter.

### Sublogarithmic partition complexity

If

\[
\ln(m+1)=o(\ln(1/\varepsilon)),
\]

then

\[
H(p_0,\ldots,p_m)
\le\ln(m+1)
=
o(\ln(1/\varepsilon)).
\]

The partition entropy costs no leading-order constant.

### Polynomial partition complexity

If

\[
m=\varepsilon^{-\gamma+o(1)},
\]

then the partition entropy can cost as much as

\[
\gamma\ln(1/\varepsilon)+o(\ln(1/\varepsilon)).
\]

This loss is leading-order and cannot simply be discarded.

Thus a strategy that replaces many local events by a common partition is potentially powerful, but it must control the entropy of the partition.

---

## 23. Overlapping witnesses: the exact fractional MGF form

Suppose the events \(E_j\) are not disjoint.

For weights \(\theta_j\ge0\), define

\[
F_\theta
=
\sum_j\theta_j1_{E_j}.
\]

Then Gibbs duality gives

\[
\boxed{
D(P\|Q)
\ge
\sum_j\theta_jP(E_j)
-
\ln\mathbb E_Q
\exp\left(\sum_j\theta_j1_{E_j}\right).
}
\tag{50}
\]

Optimizing over \(\theta\) yields a rigorous multidimensional entropic-transport lower bound.

If all the events coincide,

\[
E_1=\cdots=E_m=E,
\]

then the right side depends only on

\[
\Theta=\sum_j\theta_j,
\]

because

\[
\sum_j\theta_j1_{E_j}=\Theta1_E.
\]

Thus the entire multidimensional dual collapses to one ordinary event.

There can be no gain from counting identical witnesses many times.

This reproduces the multiplicity barrier in exactly the variational formulation relevant to leading constants.

---

## 24. Can \(0.00005784\) be improved rigorously from the capsule?

**Not from the supplied information alone.**

The four-KL identity provides

\[
\Sigma_{\mathrm{KL}}^{(4)}
\le
2n\Lambda_{\mathrm{L2}}\varepsilon
-
2\Delta H.
\tag{51}
\]

Assuming the entropy correction is nonnegative, this implies

\[
\Sigma_{\mathrm{KL}}^{(4)}
\le
2n\Lambda_{\mathrm{L2}}\varepsilon.
\tag{52}
\]

But there is no read-depth variable \(k\) on the right-hand side.

No purely algebraic optimization of (51) will manufacture the necessary logarithmic dependence on \(k\).

A new archive inequality must link:

\[
\text{small distortion at depth }k
\]

to either

\[
\text{a rare reference event},
\]

or

\[
\text{a quantitatively costly family of archive constraints}.
\]

Moreover, the generic entropy coefficient in (42) is already sharp.

Therefore, if a previous proof loses orders of magnitude, those losses must arise in archive-specific witness extraction, overlap bounds, scale conversion, localization, or another structural step—not from an inherently weak coefficient in the elementary Gibbs inequality.

Without the omitted `T81` decomposition or the proof producing \(0.00005784\), it is impossible to determine which of those steps is quantitatively dominant.

### Most promising quantitative route

A serious attack should seek a legal family of events with

\[
\begin{aligned}
\Sigma_{\mathrm{localized}}
&\le
\beta z_\tau k+o(\ln(1/\varepsilon)),
\\
\sum_j p_j\alpha_j
&\ge p_*,
\\
H(\text{witness labels})
&=o(\ln(1/\varepsilon)).
\end{aligned}
\tag{53}
\]

Then (49) gives

\[
\boxed{
\liminf
\frac{2z_\tau K^*}{\ln(1/\varepsilon)}
\ge
\frac{2p_*}{\beta}.
}
\tag{54}
\]

This is a rigorous conditional reduction and a concrete optimization target.

It is not an improvement of the accepted lower endpoint until the archive-specific hypotheses are proved.

---

# Part VI. Target Lemma 3.2(2): Dual-bank quantization and \(R_n\)

## 25. What the bounded residual does and does not imply

The capsule states

\[
R_n=n\Lambda_{\mathrm{L2}}\inf_M g_n-\ln n
\]

and supplies

\[
-2.156
\le
\liminf R_n
\le
\limsup R_n
\le
-1.4963138306.
\tag{55}
\]

Thus the remaining possible asymptotic spread is at most

\[
2.156-1.4963138306
=
\boxed{0.6596861694}.
\tag{56}
\]

Boundedness alone is compatible with:

- convergence;
- two isolated cluster points;
- a continuous interval of cluster points;
- logarithmic-phase oscillations;
- arithmetic-phase oscillations;
- mixed phases.

The single-bank model cannot decide which occurs in the dual-bank optimization.

We now derive the relevant lattice mechanisms explicitly.

---

## 26. Single-bank Hamming-ball lattice asymptotics

Let

\[
B_n(r)=\sum_{j=0}^r\binom nj.
\]

Fix \(\theta\in(0,1/2)\) and define

\[
s=h'(\theta)
=
\ln\frac{1-\theta}{\theta}>0.
\]

Let \(r_n\) be integers satisfying

\[
r_n=n\theta+u_n,
\qquad
u_n=O(\ln n).
\]

### Theorem 13 — Single-bank boundary prefactor

Uniformly for such \(u_n\),

\[
\boxed{
B_n(r_n)
=
\frac{e^{nh(\theta)+su_n}}
{\sqrt{2\pi n\theta(1-\theta)}}
\frac1{1-e^{-s}}
(1+o(1)).
}
\tag{57}
\]

### Proof

By uniform Stirling asymptotics,

\[
\binom n{r_n}
=
\frac{e^{nh(\theta)+su_n}}
{\sqrt{2\pi n\theta(1-\theta)}}
(1+o(1)),
\]

because

\[
n h(\theta+u_n/n)
=
nh(\theta)+su_n+O(u_n^2/n)
\]

and \(u_n^2/n=o(1)\).

For fixed \(\ell\ge0\),

\[
\frac{\binom n{r_n-\ell}}{\binom n{r_n}}
=
\prod_{j=0}^{\ell-1}
\frac{r_n-j}{n-r_n+j+1}
\longrightarrow
\left(\frac{\theta}{1-\theta}\right)^\ell
=
e^{-s\ell}.
\]

The ratios are dominated by a fixed summable geometric sequence for all sufficiently large \(n\).

Dominated convergence gives

\[
\frac{B_n(r_n)}{\binom n{r_n}}
\longrightarrow
\sum_{\ell=0}^\infty e^{-s\ell}
=
\frac1{1-e^{-s}}.
\]

This proves (57). \(\square\)

### Single-bank phase

If

\[
r_n=\lfloor n\theta+c\ln n+d\rfloor,
\]

define

\[
\phi_n=\{n\theta+c\ln n+d\}.
\]

Then

\[
u_n=c\ln n+d-\phi_n.
\]

Taking logarithms in (57),

\[
\begin{aligned}
\ln B_n(r_n)
={}&nh(\theta)
+
\left(sc-\frac12\right)\ln n
\\
&+sd-s\phi_n
\\
&-\frac12\ln(2\pi\theta(1-\theta))
-\ln(1-e^{-s})
+o(1).
\end{aligned}
\tag{58}
\]

The order-one fluctuation is

\[
-s\phi_n.
\]

This is the exact familiar one-bank lattice mechanism.

It is not, however, a theorem about \(R_n\).

---

## 27. Dual-bank rectangular kernels

Consider the product volume

\[
V_n(r_0,r_1)
=
B_n(r_0)B_n(r_1).
\]

This is a mathematically explicit dual-bank proxy, not an identification with the unrestricted archive optimum.

Set

\[
b=b_{\mathrm{L2}},\qquad B=B_{\mathrm{slope}},
\]

and write

\[
r_0=na+u,\qquad r_1=nb+v,
\]

with \(u,v=O(\ln n)\).

Using

\[
h(a)+h(b)=\ln2,
\]

Theorem 13 gives

\[
\boxed{
V_n(r_0,r_1)
=
\frac{2^n}{n}
C_{\square}
e^{Au+Bv}
(1+o(1)),
}
\tag{59}
\]

where

\[
\boxed{
C_{\square}
=
\frac1{
2\pi
\sqrt{a(1-a)b(1-b)}
(1-e^{-A})(1-e^{-B})
}.
}
\tag{60}
\]

The natural dual-bank reference volume \(2^n\) is reached when

\[
Au+Bv
=
\ln n-\ln C_{\square}+o(1).
\tag{61}
\]

The \(\ln n\) correction appears because the product prefactor is \(n^{-1}\).

This matches the normalization of \(R_n\) at a heuristic structural level.

It is not a proof that rectangular cells characterize the actual optimal archive.

---

## 28. The naive equal-displacement rectangular phase

Suppose, purely for the rectangular proxy, one imposes a common displacement

\[
u\approx v\approx t_n,
\]

with

\[
t_n=\frac{\ln n+r}{A+B}.
\]

Integer radii become

\[
r_0=\lfloor na+t_n\rfloor,
\qquad
r_1=\lfloor nb+t_n\rfloor.
\]

Define

\[
\phi_{0,n}=\{na+t_n\},
\qquad
\phi_{1,n}=\{nb+t_n\}.
\]

Then

\[
u=t_n-\phi_{0,n},
\qquad
v=t_n-\phi_{1,n}.
\]

Substituting into (59),

\[
\boxed{
\frac{V_n(r_0,r_1)}{2^n}
=
C_{\square}
\exp\left(
r-A\phi_{0,n}-B\phi_{1,n}
\right)
(1+o(1)).
}
\tag{62}
\]

Unlike the one-bank expression, the fluctuation now involves two coupled fractional parts.

This establishes a concrete possible phase mechanism for restricted rectangular quantization.

It still does not decide whether:

- optimal unrestricted archives must use rectangular cells;
- optimal mixtures smooth the phases;
- redistributing errors between banks cancels the fluctuation;
- codebook overlap modifies the relevant kernel.

These are precisely the issues covered by OBS-1.

---

## 29. Weighted two-bank halfspaces behave differently

The dual-bank setting has another natural kernel:

\[
W_n(s)
=
\sum_{\substack{0\le i,j\le n\\
A(i-na)+B(j-nb)\le s}}
\binom ni\binom nj.
\tag{63}
\]

This is a weighted Hamming halfspace rather than a rectangular product.

Define

\[
X_n\sim\operatorname{Bin}(n,a),
\qquad
Y_n\sim\operatorname{Bin}(n,b),
\]

independently, and let

\[
L_n=A(X_n-na)+B(Y_n-nb).
\]

Then there is an exact change-of-measure identity.

### Theorem 14 — Weighted dual-bank kernel identity

\[
\boxed{
W_n(s)
=
2^n\,
\mathbb E\left[e^{L_n}1_{\{L_n\le s\}}\right].
}
\tag{64}
\]

### Proof

For each \(i\),

\[
\begin{aligned}
\binom ni
&=
\mathbb P(X_n=i)
a^{-i}(1-a)^{-(n-i)}
\\
&=
\mathbb P(X_n=i)
\exp\bigl(nh(a)+A(i-na)\bigr).
\end{aligned}
\]

Similarly,

\[
\binom nj
=
\mathbb P(Y_n=j)
\exp\bigl(nh(b)+B(j-nb)\bigr).
\]

Multiplication gives

\[
\binom ni\binom nj
=
2^n
\mathbb P(X_n=i,Y_n=j)e^{L_n}.
\]

Sum over the weighted halfspace. \(\square\)

The identity allows a rigorous lattice/nonlattice comparison.

---

## 30. Arithmetic versus nonarithmetic weighted kernels

Let

\[
\sigma^2
=
A^2a(1-a)+B^2b(1-b).
\]

Write

\[
L_n=\sum_{\ell=1}^n \xi_\ell,
\]

where the \(\xi_\ell\) are i.i.d., centered, bounded random variables with variance \(\sigma^2\).

The support differences of \(\xi_\ell\) generate

\[
A\mathbb Z+B\mathbb Z.
\]

There are two cases.

### Case I: \(A/B\notin\mathbb Q\)

The increment distribution is nonarithmetic.

### Case II: \(A/B\in\mathbb Q\)

There exists a maximal span \(d>0\) and coprime positive integers \(p,q\) such that

\[
A=pd,\qquad B=qd.
\]

Then

\[
L_n\in -n(Aa+Bb)+d\mathbb Z.
\]

Let

\[
\mu=Aa+Bb.
\]

For a threshold \(s\), define its downward lattice displacement

\[
r_n(s)
=
s+n\mu
-
d\left\lfloor\frac{s+n\mu}{d}\right\rfloor
\in[0,d).
\tag{65}
\]

---

## 31. Exact asymptotic comparison

### Theorem 15 — Weighted halfspace lattice/nonlattice asymptotics

For every real sequence \(s_n=O(\ln n)\):

#### Nonarithmetic case

If \(A/B\notin\mathbb Q\), then

\[
\boxed{
W_n(s_n)
=
2^n
\frac{e^{s_n}}
{\sqrt{2\pi n}\,\sigma}
(1+o(1)).
}
\tag{66}
\]

#### Arithmetic case

If \(A/B\in\mathbb Q\), with maximal span \(d\), then

\[
\boxed{
W_n(s_n)
=
2^n
\frac{e^{s_n}}
{\sqrt{2\pi n}\,\sigma}
\frac{d\,e^{-r_n(s_n)}}{1-e^{-d}}
(1+o(1)).
}
\tag{67}
\]

### Proof

We use the standard lattice and nonlattice local central limit theorems for i.i.d. finite-variance sums. Their hypotheses hold because the increments here are bounded and nondegenerate.

By (64),

\[
\frac{W_n(s_n)}{2^ne^{s_n}}
=
\mathbb E\left[
e^{-(s_n-L_n)}
1_{\{L_n\le s_n\}}
\right].
\tag{68}
\]

#### Nonarithmetic case

Fix \(\Delta>0\) and partition the region \(L_n\le s_n\) into strips

\[
s_n-(j+1)\Delta<L_n\le s_n-j\Delta,
\qquad j\ge0.
\]

Let \(p_{n,j}\) be their probabilities.

Then

\[
\sum_{j\ge0}e^{-(j+1)\Delta}p_{n,j}
\le
\frac{W_n(s_n)}{2^ne^{s_n}}
\le
\sum_{j\ge0}e^{-j\Delta}p_{n,j}.
\tag{69}
\]

The nonarithmetic local central limit theorem gives, for each fixed \(j\),

\[
\sqrt n\,p_{n,j}
\longrightarrow
\frac{\Delta}{\sqrt{2\pi}\sigma},
\]

because \(s_n=O(\ln n)=o(\sqrt n)\).

The uniform form of that theorem also provides

\[
\sup_{n,j}\sqrt n\,p_{n,j}<\infty
\]

after absorbing finitely many small \(n\) into the constant.

Thus dominated convergence applied to (69) yields lower and upper limits bounded by

\[
\frac{\Delta e^{-\Delta}}
{\sqrt{2\pi}\sigma(1-e^{-\Delta})}
\]

and

\[
\frac{\Delta}
{\sqrt{2\pi}\sigma(1-e^{-\Delta})},
\]

respectively.

Letting \(\Delta\downarrow0\), both converge to

\[
\frac1{\sqrt{2\pi}\sigma}.
\]

This proves (66).

#### Arithmetic case

The largest possible lattice point not exceeding \(s_n\) is

\[
s_n-r_n(s_n).
\]

Therefore,

\[
\begin{aligned}
\frac{W_n(s_n)}{2^ne^{s_n}}
&=
e^{-r_n(s_n)}
\sum_{j\ge0}e^{-jd}
\\
&\qquad\cdot
\mathbb P\left(
L_n=s_n-r_n(s_n)-jd
\right).
\end{aligned}
\tag{70}
\]

The lattice local central limit theorem gives, for every fixed \(j\),

\[
\sqrt n\,
\mathbb P\left(
L_n=s_n-r_n(s_n)-jd
\right)
\to
\frac d{\sqrt{2\pi}\sigma}.
\]

Uniform boundedness and geometric summability permit dominated convergence.

Thus

\[
\frac{W_n(s_n)}{2^ne^{s_n}}
=
\frac1{\sqrt{2\pi n}\sigma}
\frac{d e^{-r_n(s_n)}}{1-e^{-d}}
(1+o(1)).
\]

This proves (67). \(\square\)

---

## 32. What this comparison establishes

The difference between rectangular and weighted dual-bank kernels is fundamental.

| Kernel | Boundary prefactor | Potential order-one lattice correction |
|---|---:|---|
| Single-bank ball | \(n^{-1/2}\) | One fractional part |
| Dual-bank rectangle | \(n^{-1}\) | Two coupled fractional parts |
| Weighted dual-bank halfspace, nonarithmetic | \(n^{-1/2}\) | None at this asymptotic order |
| Weighted dual-bank halfspace, arithmetic | \(n^{-1/2}\) | Weighted one-dimensional lattice phase |

This is an explicit demonstration that dual-bank optimization can change or eliminate a one-bank lattice mechanism.

It also shows that different dual-bank geometries can change even the coefficient of \(\ln n\).

For example, the weighted-halfspace threshold needed to make \(W_n(s_n)\) comparable to \(2^n\) is

\[
s_n=\frac12\ln n+O(1),
\]

whereas the rectangular geometry requires

\[
Au+Bv=\ln n+O(1).
\]

Accordingly, the halfspace proxy cannot simply be substituted for the actual `FK` kernel responsible for the stated normalization of \(R_n\).

This is an important guard against an incorrect solution.

### Arithmetic caveat

The approximate numerical values of \(a,b,A,B\) do not establish whether \(A/B\) is rational.

An exact rationality or irrationality claim requires the precise defining equations of the crossover roots and a separate proof.

The preceding theorem is valid in both cases without presuming which one holds.

---

# Part VII. Exact extremal kernel equations for the convergence question

## 33. The correct question is whether the optimized kernel is phase-flat

The key distinction is between a phase-dependent *candidate construction* and a phase-dependent *optimized value*.

Suppose a normalized dual-bank optimization admits an asymptotic representation

\[
R_n=\inf_{u\in\mathcal U_n}
\mathcal K_n(\theta_n,u)+o(1),
\tag{71}
\]

where:

- \(\theta_n\) is an arithmetic or logarithmic phase;
- \(u\) parametrizes legal kernel choices, mixtures, allocation profiles, or cell shapes;
- \(\mathcal K_n\) is the corresponding normalized extremal cost.

The actual oscillation question concerns the optimized kernel, not each individual kernel.

Define the limiting envelope

\[
\boxed{
\mathcal R(\theta)
=
\inf_{u\in\mathcal U}\mathcal K(\theta,u).
}
\tag{72}
\]

Even when every individual function

\[
\theta\mapsto\mathcal K(\theta,u)
\]

is nonconstant, \(\mathcal R\) may be constant.

### Example

Let \(\theta,u\in\mathbb R/\mathbb Z\), with circular distance \(d_{\mathbb T}\), and set

\[
\mathcal K(\theta,u)=d_{\mathbb T}(\theta,u)^2.
\]

Every fixed \(u\) produces a nonconstant oscillating function.

But

\[
\inf_u\mathcal K(\theta,u)=0
\]

for every phase.

Thus an optimized family can completely eliminate the oscillation of each fixed construction.

This is the exact mathematical reason a one-bank or fixed-kernel oscillation cannot settle `T3.2b`.

---

## 34. Phase-envelope convergence theorem

### Theorem 16 — Exact cluster-set criterion

Let \(\Theta\) and \(\mathcal U\) be compact metric spaces.

Suppose

\[
\mathcal K:\Theta\times\mathcal U\to\mathbb R
\]

is continuous, and

\[
R_n
=
\inf_{u\in\mathcal U}\mathcal K(\theta_n,u)+e_n,
\qquad e_n\to0.
\tag{73}
\]

Let

\[
\Theta_\infty
=
\bigcap_{N\ge1}
\overline{\{\theta_n:n\ge N\}}
\]

be the cluster set of the phase sequence.

Define

\[
\mathcal R(\theta)
=
\min_{u\in\mathcal U}\mathcal K(\theta,u).
\]

Then:

\[
\boxed{
\operatorname{Clust}(R_n)
=
\mathcal R(\Theta_\infty).
}
\tag{74}
\]

In particular,

\[
\boxed{
\liminf R_n
=
\min_{\theta\in\Theta_\infty}
\mathcal R(\theta),
}
\tag{75}
\]

\[
\boxed{
\limsup R_n
=
\max_{\theta\in\Theta_\infty}
\mathcal R(\theta).
}
\tag{76}
\]

Therefore,

\[
\boxed{
R_n\text{ converges}
\iff
\mathcal R
\text{ is constant on }\Theta_\infty.
}
\tag{77}
\]

### Proof

Continuity on the compact product gives uniform continuity.

For \(\theta,\theta'\in\Theta\),

\[
|\mathcal R(\theta)-\mathcal R(\theta')|
\le
\sup_{u\in\mathcal U}
|\mathcal K(\theta,u)-\mathcal K(\theta',u)|.
\]

The right side tends to zero as \(\theta'\to\theta\), so \(\mathcal R\) is continuous.

If \(\theta_{n_j}\to\theta\), then

\[
R_{n_j}
=
\mathcal R(\theta_{n_j})+e_{n_j}
\to
\mathcal R(\theta).
\]

Conversely, let \(r\) be a cluster point of \(R_n\). Choose a subsequence \(R_{n_j}\to r\). Compactness yields a further subsequence along which

\[
\theta_{n_j}\to\theta\in\Theta_\infty.
\]

The preceding argument gives

\[
r=\mathcal R(\theta).
\]

This proves (74), and the extrema and convergence criterion follow. \(\square\)

---

## 35. A natural two-dimensional logarithmic phase

For the equal-displacement rectangular model, the natural phase vector is

\[
\theta_n
=
\left(
\left\{na+\frac{\ln n}{\Lambda}\right\},
\left\{nb+\frac{\ln n}{\Lambda}\right\}
\right)
\in\mathbb T^2,
\tag{78}
\]

where

\[
\Lambda=A+B.
\]

This can be written

\[
\theta_n
=
n\alpha+\ln n\,\beta
\pmod1,
\]

with

\[
\alpha=(a,b),
\qquad
\beta=(1/\Lambda,1/\Lambda).
\]

A useful arithmetic fact is available without knowing whether \(1,a,b\) are rationally independent.

### Theorem 17 — Phase cluster subgroup

Let

\[
\theta_n=n\alpha+\ln n\,\beta\pmod1
\]

on \(\mathbb T^d\).

Define

\[
H=\overline{\{m\alpha:m\in\mathbb Z\}},
\]

and

\[
L=\overline{\{t\beta:t\in\mathbb R\}}.
\]

Then

\[
\boxed{
\Theta_\infty=H+L.
}
\tag{79}
\]

### Proof

Every \(\theta_n\) lies in \(H+L\), which is compact, so

\[
\Theta_\infty\subseteq H+L.
\]

For the converse, fix \(h\in H\), \(\ell\in L\).

The positive-time orbit of the continuous rotation \(t\mapsto t\beta\) is recurrent and dense in \(L\). Hence there are \(t_j\to\infty\) such that

\[
t_j\beta\to\ell.
\]

For each \(j\), choose \(M_j\) so that

\[
\{m\alpha:0\le m\le M_j\}
\]

is a \(1/j\)-net of \(H\). Such a finite net exists because the nonnegative orbit is dense in the compact rotation subgroup \(H\).

Choose the \(t_j\) sufficiently large also to ensure

\[
M_je^{-t_j}\to0.
\]

Put

\[
N_j=\lfloor e^{t_j}\rfloor.
\]

By the net property, choose \(0\le m_j\le M_j\) such that

\[
(N_j+m_j)\alpha\to h.
\]

Set

\[
n_j=N_j+m_j.
\]

Since

\[
\ln n_j-t_j\to0,
\]

we also have

\[
\ln n_j\,\beta\to\ell.
\]

Thus

\[
\theta_{n_j}\to h+\ell.
\]

Every point of \(H+L\) is a cluster point. \(\square\)

For the two-bank phase (78), \(L\) is the diagonal circle.

The difference map

\[
\pi(x,y)=x-y\pmod1
\]

annihilates \(L\).

Consequently,

\[
\boxed{
\Theta_\infty
=
\left\{
(x,y)\in\mathbb T^2:
x-y\in\overline{\{m(a-b):m\in\mathbb Z\}}
\right\}.
}
\tag{80}
\]

### Corollary

If \(a-b\) is irrational, then

\[
\Theta_\infty=\mathbb T^2.
\]

If \(a-b=p/q\) in lowest terms, then

\[
\Theta_\infty
=
\bigcup_{j=0}^{q-1}
\left\{
(x,y):x-y=j/q\pmod1
\right\}.
\]

This is a particularly useful testable conclusion.

Even when \(a-b\) is rational, logarithmic phases generally leave entire circles of possible cluster points. Sampling only \(n\bmod p\) is therefore insufficient to resolve a logarithmic-phase oscillation.

Again, this conclusion applies if the corresponding phase system actually governs the `FK` optimization.

---

## 36. Explicit candidate extremal equations

A useful way to formulate the missing `FK` theorem is through an optimization over lattice offsets.

Let

\[
\theta=(\theta_0,\theta_1)\in\mathbb T^2,
\]

and consider integer offsets

\[
(i,j)\in\mathbb Z^2.
\]

Define the local weighted surplus

\[
s_\theta(i,j)
=
A(i-\theta_0)+B(j-\theta_1).
\tag{81}
\]

The leading local rectangular shell weight suggested by Stirling asymptotics is proportional to

\[
w_\theta(i,j)=e^{s_\theta(i,j)}.
\tag{82}
\]

Let \(u_{ij}\) represent a hypothetical admissible fractional selection profile.

A generic phase-dependent optimization could take the form

\[
\boxed{
\begin{aligned}
\mathcal R(\theta)
=
\inf_{r,u}\quad &r\\
\text{subject to}\quad
&\mathcal N_\theta(r,u)\ge1,
\\
&\mathcal D_{0,\theta}(r,u)\le0,
\\
&\mathcal D_{1,\theta}(r,u)\le0,
\\
&u\in\mathcal A_{\mathrm{FK}}(\theta).
\end{aligned}
}
\tag{83}
\]

Here:

- \(\mathcal N_\theta\) is the normalized volume or coverage functional;
- \(\mathcal D_{0,\theta}\) and \(\mathcal D_{1,\theta}\) are the two bank-specific distortion constraints;
- \(\mathcal A_{\mathrm{FK}}(\theta)\) encodes actual archive realizability.

The local asymptotic factors (81)–(82) are mathematically derived. The remaining functionals must come from the omitted archive optimization.

It would be incorrect to declare all profiles

\[
0\le u_{ij}\le1
\]

admissible without proving a realizability theorem.

A local shell profile is not automatically an archive partition, much less an optimal archive partition.

---

## 37. Exact testable hypotheses for `T3.2b`

The convergence question can now be separated into four precise hypotheses.

### Hypothesis FK-1 — Uniform phase reduction

There is a compact phase space \(\Theta\), a compactified legal kernel class \(\mathcal U\), and a continuous kernel \(\mathcal K\) such that

\[
\boxed{
R_n
=
\min_{u\in\mathcal U}
\mathcal K(\theta_n,u)
+o(1)
}
\tag{84}
\]

uniformly in the relevant archive choices.

This is the main structural reduction.

### Hypothesis FK-2 — Phase-flat optimized kernel

For some

\[
C\in[-2.156,-1.4963138306],
\]

\[
\boxed{
\min_{u\in\mathcal U}
\mathcal K(\theta,u)
=C
\quad\forall\theta\in\Theta_\infty.
}
\tag{85}
\]

Together with FK-1, this proves convergence.

### Hypothesis FK-3 — Certified phase separation

There exist \(\theta_-,\theta_+\in\Theta_\infty\) and verified bounds

\[
\inf_u\mathcal K(\theta_-,u)\le U_-,
\]

\[
\inf_u\mathcal K(\theta_+,u)\ge L_+,
\]

such that

\[
\boxed{
U_-<L_+.
}
\tag{86}
\]

Together with FK-1, this proves persistent oscillation and gives

\[
\limsup R_n-\liminf R_n
\ge L_+-U_->0.
\]

Crucially, the upper and lower bounds must concern the same unrestricted dual-bank optimization.

### Hypothesis FK-4 — Uniform truncation certificate

If the limiting kernel involves infinitely many lattice offsets, establish an explicit truncation error

\[
\sup_{\theta\in\Theta_\infty}
|\mathcal R(\theta)-\mathcal R_L(\theta)|
\le\rho(L),
\qquad
\rho(L)\to0.
\tag{87}
\]

Then certified finite-dimensional optimization can prove oscillation whenever

\[
U_{-,L}+\rho(L)
<
L_{+,L}-\rho(L).
\tag{88}
\]

This supplies a rigorous computational route that avoids mistaking finite-dimensional numerical variation for genuine asymptotic oscillation.

---

## 38. Verdict on `T3.2b`

The mathematical analysis establishes three significant facts:

1. Two-bank rectangular kernels retain coupled order-one lattice phases.
2. Weighted two-bank kernels can lose the lattice phase altogether in the nonarithmetic regime.
3. Even persistent fluctuations of every fixed kernel do not imply fluctuations of the optimized kernel.

Thus both convergence and oscillation remain mathematically plausible.

The exact missing theorem is not a further one-bank Edgeworth expansion. It is a uniform asymptotic characterization of the unrestricted dual-bank extremal kernel, including archive realizability and optimization over all legal phase-dependent choices.

---

# Part VIII. Frontier benchmark challenge card

The original capsule combines several conjectures whose logical relationship is not yet established. For frontier theorem proving, it is preferable to expose the smallest independently verifiable residues.

I recommend the following three-track benchmark.

---

# BENCHMARK A — Global adaptive information allocation without multiplicity caps

**Identifier:** `R304-L2-T22C-GLOBAL-ALLOC`

**Difficulty:** Frontier research.

**Mathematical focus:** Adaptive entropy inequalities, information allocation, archive-specific combinatorial expansion.

## Given

A legal dual-bank archive with uniform source banks, alphabet size at most \(2^n\), and the exact four-KL budget

\[
\Sigma^{(4)}_{\mathrm{KL}}
=
2n[A(D_0-a)+B(D_n-b)]-2\Delta H.
\]

An unrestricted family of legal target-specific adaptive decision trees, with:

- no cross-target cache;
- no per-word column-use cap;
- no assumption of pairing;
- legal full two-sided witness accounting.

The complete archive specification, including `N1–N5`, must be attached to the benchmark.

## Known information-theoretic identities

For each single adaptive filtration,

\[
\mathrm{TC}_{\mathrm{root}}
=
\mathbb E\sum_v
\sum_{j\ne i(v)}
I(Z_{i(v)};Z_j\mid v)
+
\mathbb E\mathrm{TC}_{\mathrm{leaf}}.
\]

For joint-rest redundancy,

\[
J_{\mathrm{joint}}
=
J_{\mathrm{pair}}
+
\Xi,
\]

where

\[
\Xi=
\mathrm{TC}(Z_{\mathrm{rest}}\mid Z_i)
-
\mathrm{TC}(Z_{\mathrm{rest}}).
\]

No sign restriction on \(\Xi\) may be presumed.

## Task A1 — Structural allocation theorem

Construct a legal common budget decomposition or flow network with nonnegative atom capacities \(d_\omega\), witness demands \(b_r\), and legal support sets \(A_r\), such that

\[
\sum_\omega d_\omega
\le
C_1\Sigma_{\mathrm{KL}}^{(4)}
\]

and, at the scale sufficient for the critical-midband proof,

\[
\boxed{
\sum_{r\in J}b_r
\le
C_2
\sum_{\omega\in\cup_{r\in J}A_r}
d_\omega
\qquad\forall J.
}
\tag{89}
\]

The constants must be independent of unrestricted raw column multiplicity.

A different potential is permitted if it supplies the same quantitative archive conclusion.

## Task A2 — Complete the critical-midband argument

Using the resulting structural theorem and the actual archive witness definitions, establish the intended unrestricted `T2.1b/T2.2c` statement in its correct quantifier direction.

If the formal goal is an upper bound on \(K^*\), produce a legal construction. If the unrestricted result is a converse for all adaptive trees, prove the corresponding lower bound. These are not interchangeable.

## Acceptable alternative outcome

Construct an admissible archive family proving that a precisely specified candidate allocation inequality cannot hold.

A counterexample to the allocation inequality is a method-refutation result only, unless it also violates the claimed archive theorem.

## Forbidden shortcuts

- Applying a one-tree TC budget independently to every target and summing.
- Assuming joint-rest redundancy telescopes.
- Assuming nonpositive signed interaction.
- Counting only realized true-path occurrences.
- Imposing a hidden multiplicity cap.
- Replacing two-sided admissibility by a one-sided envelope.
- Treating a generic overlapping-information counterexample as an archive counterexample without an embedding.

## Minimal unit tests

A candidate proof must correctly handle:

1. The \(N\)-bit parity distribution with joint-rest amplification \(N-1\).
2. \(m\) identical one-read trees with aggregate telescoping charge \(m\delta\).
3. A rare history of probability \(v\) with residual KL of order \(\delta/v\).
4. A shared-observable tilt with response \(m\sqrt{2\delta}\).
5. A family of high-degree witnesses admitting a bounded-congestion fractional assignment.

---

# BENCHMARK B — Unrestricted leading-constant amplification

**Identifier:** `R304-L2-T12B-ENTROPIC-CERT`

**Difficulty:** Frontier research.

**Mathematical focus:** Sharp converse bounds, constrained minimax, rare-event transport.

## Given

The full admissible archive and decoder specification.

The known normalized leading-constant interval

\[
0.00005784
\le
\liminf
\frac{2z_\tau K^*}{\ln(1/\varepsilon)}
\le
\limsup
\frac{2z_\tau K^*}{\ln(1/\varepsilon)}
\le1,
\]

to the extent established by the supplied prior results, where

\[
z_\tau=A\varepsilon+B\min(\varepsilon,\tau),
\qquad
\tau(\varepsilon)\to0.
\]

## Task B1 — Two-orders-of-magnitude milestone

Prove

\[
\boxed{
\liminf_{\varepsilon\downarrow0}
\frac{2z_\tau K^*(\varepsilon,\tau)}
{\ln(1/\varepsilon)}
\ge0.01.
}
\tag{90}
\]

This is a factor exceeding \(172\) over the quoted lower endpoint.

The result must be uniform over the intended schedules \(\tau(\varepsilon)\to0\), including \(\tau\equiv0\), unless an explicitly narrower theorem is submitted.

## Task B2 — Sharp constant

Determine whether

\[
\boxed{
\lim_{\varepsilon\downarrow0}
\frac{2z_\tau K^*(\varepsilon,\tau)}
{\ln(1/\varepsilon)}
=1.
}
\tag{91}
\]

If not, establish the actual limiting constant, schedule dependence, or rigorously separated liminf and limsup.

## Exact certificate format

For

\[
k_c=\left\lfloor
\frac{c\ln(1/\varepsilon)}{2z_\tau}
\right\rfloor,
\]

prove archive infeasibility by finding legal separating multipliers

\[
\lambda\in\Delta_3
\]

such that

\[
\inf_{s\in\mathfrak S_{n,k_c}}
\lambda\cdot(v_s-c_{\varepsilon,\tau})>0
\]

for all relevant word lengths.

An alternative acceptable certificate is a legal entropic-witness argument proving

\[
D_{\mathrm{localized}}
\le
\beta z_\tau k+o(\ln(1/\varepsilon)),
\]

and

\[
D_{\mathrm{localized}}
\ge
p_*\ln(1/\varepsilon)
-o(\ln(1/\varepsilon)),
\]

with

\[
\frac{2p_*}{\beta}\ge c.
\]

## Forbidden shortcuts

- Replacing \(k=\Theta(\varepsilon^{-1}\ln(1/\varepsilon))\) by logarithmic depth without a proved compression.
- Using the positive-TC worst-case greedy ratio as a nonzero lower bound.
- Discarding leading-order partition entropy.
- Claiming the equal-block constant applies to unrestricted trees.
- Assuming a favorable signed potential is nonnegative.
- Substituting a one-sided distortion constraint for the full legal constraints.

## Scoring milestones

| Certified lower coefficient | Improvement factor |
|---:|---:|
| \(0.001\) | \(17.29\times\) |
| \(0.01\) | \(172.89\times\) |
| \(0.1\) | \(1728.91\times\) |
| \(0.5\) | \(8644.54\times\) |
| \(1\) | \(17289.07\times\) |

A rigorous intermediate coefficient is a legitimate research result even if it does not determine the exact limit.

---

# BENCHMARK C — Optimized dual-bank phase rigidity

**Identifier:** `R304-L2-T32B-FK-PHASE`

**Difficulty:** Frontier research.

**Mathematical focus:** Sharp finite-block asymptotics, lattice local limits, constrained discrete optimization, phase rigidity.

## Given

The exact unrestricted dual-bank objective

\[
R_n=n\Lambda\inf_M g_n-\ln n
\]

and the pre-established bounds

\[
-2.156\le\liminf R_n
\le\limsup R_n
\le-1.4963138306.
\]

The omitted exact `FK` functional and archive realizability rules must be included in the official benchmark instance.

## Task C1 — Derive the actual phase kernel

Prove a uniform asymptotic representation

\[
\boxed{
R_n=
\inf_{u\in\mathcal U}
\mathcal K(\theta_n,u)+o(1),
}
\tag{92}
\]

or another equally precise representation of the optimized dual-bank residual.

Specify:

1. The actual phase space \(\Theta\);
2. The phase sequence \(\theta_n\);
3. All legal kernel degrees of freedom \(u\);
4. Archive realizability;
5. Uniform remainder estimates;
6. The cluster set \(\Theta_\infty\).

If the phase sequence is

\[
\theta_n=n\alpha+\ln n\,\beta\pmod1,
\]

the cluster subgroup theorem (79) is available as a preliminary lemma.

## Task C2 — Resolve phase rigidity

Prove one of the following alternatives.

### Convergence

There exists \(C\) such that

\[
\boxed{
\inf_{u\in\mathcal U}\mathcal K(\theta,u)=C
\qquad
\forall\theta\in\Theta_\infty.
}
\tag{93}
\]

Then prove

\[
R_n\to C.
\]

### Oscillation

There exist phases \(\theta_-,\theta_+\in\Theta_\infty\) and a certified \(\Delta>0\) such that

\[
\boxed{
\inf_u\mathcal K(\theta_+,u)
-
\inf_u\mathcal K(\theta_-,u)
\ge\Delta.
}
\tag{94}
\]

Then prove

\[
\limsup R_n-\liminf R_n\ge\Delta.
\]

## Strong computational certificate

A computer-assisted proof is acceptable if it supplies:

- a rigorous uniform truncation error \(\rho(L)\);
- interval-certified extremal upper and lower bounds;
- a proof that the selected phases belong to the true cluster set;
- a strict separation

\[
U_{-,L}+\rho(L)<L_{+,L}-\rho(L).
\]

## Forbidden shortcuts

- Transferring oscillation from a single-bank optimum.
- Establishing oscillation for one fixed legal construction only.
- Replacing the unrestricted archive by rectangular cells without an optimality theorem.
- Substituting a weighted halfspace whose logarithmic prefactor differs from the actual problem.
- Inferring irrationality from numerical approximations.
- Inferring asymptotic oscillation from finite-size numerical fluctuations.
- Sampling only residue classes \(n\bmod p\) without controlling logarithmic phase.

---

# Part IX. Final synthesis

The most useful outcome of the present attack is the identification of **three different mathematical residues**, rather than a single undifferentiated duality conjecture.

## Residue I — Conditional interaction and global overlap

The exact adaptive path identity is

\[
\boxed{
\mathbb E\sum J_{\mathrm{joint}}
=
\mathrm{TC}_{\mathrm{root}}
-
\mathbb E\mathrm{TC}_{\mathrm{leaf}}
+
\mathbb E\sum\Xi.
}
\]

The signed term \(\Xi\) can accumulate linearly even when initial TC is constant.

Separately, correctly telescoping local charges can be attributed arbitrarily many times to separately rooted trees.

These are distinct obstacles. A successful archive proof must address both, or avoid both through an alternative potential.

The sharp abstract allocation criterion is

\[
\boxed{
\sup_J
\frac{\sum_{r\in J}b_r}
{\sum_{\omega\in\mathcal N(J)}d_\omega}
<\infty.
}
\]

This is the most concrete candidate for replacing raw multiplicity assumptions.

---

## Residue II — Quantitative archive witness extraction

The Gibbs variational inequality is already exact:

\[
\sup_{D(P\|Q)\le\delta}\mathbb E_PF
=
\inf_{\lambda>0}
\frac{\delta+\ln\mathbb E_Qe^{\lambda F}}{\lambda}.
\]

Therefore, an improvement of the leading constant cannot come from merely rewriting this identity.

It must come from a better archive-specific observable, joint MGF estimate, rare-event mass certificate, or localization inequality.

The precise coefficient extraction target is

\[
\boxed{
\liminf
\frac{2z_\tau K^*}{\ln(1/\varepsilon)}
\ge
\frac{2p_*}{\beta}.
}
\]

Obtaining \(p_*/\beta\ge0.005\) would already produce the first requested orders-of-magnitude improvement.

---

## Residue III — Phase rigidity after unrestricted optimization

The correct asymptotic quantity is the optimized kernel

\[
\mathcal R(\theta)=\inf_u\mathcal K(\theta,u),
\]

not the phase response of a selected construction.

Once a uniform kernel representation is proved,

\[
\boxed{
\limsup R_n-\liminf R_n
=
\max_{\Theta_\infty}\mathcal R
-
\min_{\Theta_\infty}\mathcal R.
}
\]

The convergence question becomes an exact extremal phase-rigidity problem.

The explicit dual-bank comparison in this report shows that changing the boundary geometry can preserve, modify, or eliminate lattice fluctuations. No single-bank inference is justified.

---

## Overall conclusion

The shared tilted-KL potential is a valid and powerful common language, but the supplied results do not establish the proposed bidirectional R304–Theory B duality.

What can be established rigorously is more specific:

- the proposed joint-rest KL charging requires an essential signed interaction correction;
- unrestricted separately rooted multiplicity defeats naive additive charging even at arbitrarily small KL;
- conditional square-root stability survives a common legal history partition;
- the global overlap obstruction admits exact additive, fractional-transport, and log-MGF formulations;
- the unrestricted leading constant admits a direct archive minimax certificate, while the proposed perturbed greedy-ratio surrogate is degenerate;
- dual-bank quantization admits fundamentally different lattice mechanisms, and convergence depends on phase-flatness of the optimized legal extremal kernel.

**The strongest next theorem to pursue is the archive-specific global allocation or collective-potential theorem in Benchmark A.** It attacks the first point at which the general information identities cease to suffice, without relying on illegal multiplicity assumptions, without conflating a failed method with a failed target theorem, and without importing single-bank behavior into the dual-bank infimum.
