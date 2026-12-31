# Continuation: 05_unified_five_laws_redteam_and_challenges

> **Model**: `gpt-6.3-astra` | **Effort**: `medium` | **Prev**: `resp_0020d8eb3acb6fa9006b365a26db5487d281107a5a6f25c6df` | **Resp**: `resp_0020d8eb3acb6fa9006b36604c131c87d296dee838109f4cb7` | **Status**: `completed` | **Elapsed**: `585.56s` | **Usage**: `{"input_tokens": 11537, "input_tokens_details": {"cache_write_tokens": 11534, "cache_write_tokens_details": {"ttl_12h_tokens": 0, "ttl_30m_tokens": 11534}, "cached_tokens": 0}, "output_tokens": 20631, "output_tokens_details": {"reasoning_tokens": 0}, "total_tokens": 32168}`

---

# EM-FloatFormer — Independent Research Architecture Review

## Mechanics of Quotient-Bounded Physical Intelligence

**Scope:** Mathematical architecture, theorem unification, research positioning, machine-verifiable open problems, and external scientific outreach.

**Review basis:** The supplied master-object specification, theorem inventory, provenance metadata, and unified monograph blueprint. I have not independently inspected the referenced repositories, executed the Lean builds, reproduced the numerical certificates, or reviewed the complete manuscripts. In particular, the supplied Theory B open-problem inventory is truncated. I distinguish your reported results from deductions made in this review and from proposed new conjectures.

---

# Executive verdict

**There is a genuine mathematical research program here. There is not yet sufficient evidence of a single unified mathematical theorem.**

That distinction should govern the entire release.

The strongest interpretation of your work is not that five apparently unrelated phenomena happen to admit a common six-tuple notation. It is that several fundamental problems of resource-constrained inference can be expressed through:

1. **The distinctions an observation system preserves.**
2. **The distinctions a finite representation destroys.**
3. **The distinctions additional experiments can recover.**
4. **The decisions or interventions that remain valid despite unresolved uncertainty.**

These are potentially parts of one mathematical theory.

However, your present architecture mixes several different levels of mathematical abstraction: quotient spaces, statistical experiments, rate-distortion theory, decision trees, convex optimization, computability, physical signal processing, conformal inference, and neural-network validation.

Some of these have strong mathematical bridges. Others currently share only vocabulary.

My assessment, conditional on the accuracy of the supplied inventory:

| Dimension | Assessment | Principal issue |
|---|---:|---|
| Research ambition | 9/10 | Broad enough to support a substantial program |
| Internal mathematical coherence of individual pillars | Potentially high | Requires independent manuscript review |
| Master-object expressiveness | 9/10 | Almost too expressive |
| Master-object explanatory power | 4/10 | Few consequences appear to follow from the tuple alone |
| R304–Theory B bridge | 6/10 | Genuine shared machinery, incomplete theorem-level transfer |
| Quotient–memory bridge | 8/10 | Strongest candidate for foundational unification |
| Inference–editing bridge | 6/10 | Requires a common decision-theoretic formulation |
| Continuous gauge–finite memory bridge | 5/10 | Missing regularity and approximation theorems |
| Empirical–mathematical correspondence | 4/10 | Model-to-experiment implication remains underspecified |
| Formal verification transparency | 7/10 | Good status discipline, but theorem coverage needs auditing |
| External benchmark readiness | 5/10 | Needs frozen definitions and independent acceptance infrastructure |

**The central recommendation:**

> Organize EM-FloatFormer as a unified theory of constrained statistical experiments, with five quantitative laws, rather than as a collection of five results asserted to be one theorem.

Then earn the stronger unification claim by proving transfer theorems that cannot be obtained from notation alone.

---

# PART I — BRUTAL RED-TEAM ARCHITECTURAL AUDIT

## 1. The fundamental objection: your master object currently explains too much

Your object is

\[
\mathcal I
=
(\mathcal X,G,\mathcal W,\mathcal R,\mathcal C,\mathcal Q).
\]

Almost every statistical learning system, communication protocol, adaptive control system, and constrained decision problem could be represented by some choice of these six components.

That is not inherently a defect. Probability spaces and statistical experiments are also extremely general.

The problem is that generality becomes scientifically meaningful only when it supports **nontrivial theorems that depend on the shared structure**.

A hostile referee will ask:

> What result becomes provable because these problems are instances of your master object, rather than because each was independently analyzed and subsequently assigned six common labels?

At present, much of the supplied blueprint does not answer that question.

### The removal test

Remove each component of the tuple and ask which theorem becomes false.

| Component | Necessary for | Apparently unnecessary for |
|---|---|---|
| \(\mathcal X\) | Essentially everything | — |
| \(G\) | Gauge identifiability and invariant decision results | Generic R304 and Theory B bounds |
| \(\mathcal W\) | Statistical experiments and information bounds | Abstract deterministic fiber statements |
| \(\mathcal R\) | Memory and archive results | Unconditioned greedy-tree comparisons |
| \(\mathcal C\) | Adaptive querying and experiment design | Static quotient factorization |
| \(\mathcal Q\) | Decision-specific loss and editing | Bare information inequalities |

This is evidence of a **modular theory**, not yet evidence of a logically irreducible six-component theorem.

### Required repair

Define a small mathematical core and typed extensions.

For example:

\[
\boxed{
\mathfrak E
=
(\mathsf X,\mathsf H,\mathsf A,
P,\mathfrak P,\mathfrak D,L)
}
\]

where:

- \(\mathsf X\): latent states;
- \(\mathsf H\): observable histories;
- \(\mathsf A\): decision or intervention space;
- \(P\): source and experiment law;
- \(\mathfrak P\): admissible acquisition and memory policies;
- \(\mathfrak D\): admissible terminal decisions;
- \(L\): decision loss.

Then attach additional structures:

\[
\begin{aligned}
\textsf{GaugeExperiment}
&=\mathfrak E+\text{group action},\\
\textsf{ArchiveExperiment}
&=\mathfrak E+\text{memory constraint},\\
\textsf{AdaptiveExperiment}
&=\mathfrak E+\text{causal query filtration},\\
\textsf{RobustExperiment}
&=\mathfrak E+\text{compatible-world set},\\
\textsf{EditableExperiment}
&=\mathfrak E+\text{controlled response model}.
\end{aligned}
\]

Keep the six-tuple as the public organizational interface. Do not require every mathematical theorem to use every slot.

That is both cleaner and more defensible.

---

## 2. The five laws should be consequences of one decision-value object

The supplied material does not contain complete canonical statements of all five proposed laws. I therefore recommend the following reconstruction rather than representing it as an already-established theorem inventory.

### The common value function

Let \(T=T_{\mathrm{lat}}(X)\), let \(\Pi_{b,k}\) denote the admissible policies with memory budget \(b\) and acquisition budget \(k\), and let \(H^\pi\) be the resulting terminal history.

For a compatible family of worlds \(\mathcal V\), define

\[
\boxed{
\mathfrak R_{\mathcal I}(b,k)
=
\inf_{\pi\in\Pi_{b,k}}
\inf_{d\in\mathfrak D_{\mathrm{safe}}}
\sup_{P\in\mathcal V}
\mathbb E_P
\left[
L\bigl(T,d(H^\pi)\bigr)
\right].
}
\]

Additional arguments should be exposed whenever necessary:

\[
\mathfrak R_{\mathcal I}
(b,k,\delta,\tau,\mathcal V).
\]

These can describe reference-model uncertainty, safety tolerances, measurement budgets, and compatible-world uncertainty.

This expression is not itself a deep theorem. It is the correct object on which deep theorems can act.

### The five-law architecture

| Law | Mathematical question | Principal research components |
|---|---|---|
| **I. Observable Quotient Law** | Which distinctions are identifiable or decision-relevant? | UMT-3, U(1), gauge limits, hardware, co-channel separation |
| **II. Minimum Representation Law** | How much memory preserves the required distinctions? | Theory A, UMT-2, finite envelopes |
| **III. Adaptive Recovery Law** | How much additional acquisition compensates for lost memory? | R304 L1/L2 |
| **IV. Information Acquisition Law** | How close can computationally restricted acquisition come to optimal acquisition? | Theory B-1780 |
| **V. Robust Intervention Law** | Which decisions or edits remain valid across unresolved worlds? | M01 v1/v2, constrained editing, experiment design |

UMT-1 should occupy the foundational layer if it supplies common mathematical machinery.

AGY-1 and the Qwen3.5-4B-EM releases should initially occupy the **statistical and experimental validation layer**, unless explicit theorem-level reductions establish them as additional mathematical specializations.

This is a more coherent architecture than treating every project as another independent fundamental law.

---

# 3. Law I — Observable Quotient Law

## 3.1 What is mathematically genuine

There is a strong common structure connecting:

- phase invariance;
- archive collisions;
- observational indistinguishability;
- non-identifiable model parameters;
- impossible inverse edits.

All involve equivalence relations that prevent downstream decisions from distinguishing certain states.

For a deterministic observation map

\[
S:\mathsf X\to\mathsf Z,
\]

define

\[
x\sim_S x'
\iff
S(x)=S(x').
\]

A target \(T\) is exactly recoverable from \(S\) if and only if it is constant on every fiber:

\[
\boxed{
T=d\circ S
\iff
S(x)=S(x')
\Longrightarrow
T(x)=T(x').
}
\]

This is a legitimate foundational theorem spanning the archive and quotient pillars.

It becomes substantially more useful when lifted to decision probabilities.

For a finite target with zero-one loss, the Bayes error after observing \(S\) is

\[
\boxed{
R^*(S)
=
1-
\sum_s
\max_t P(T=t,S=s).
}
\]

For finite-target log loss,

\[
R^*_{\log}(S)=H(T\mid S).
\]

For squared error with square-integrable targets,

\[
R^*_{\mathrm{sq}}(S)
=
\mathbb E\!\left[
\operatorname{Var}(T\mid S)
\right].
\]

These are different quantitative responses to the same informational partition.

That is genuine unification.

---

## 3.2 What is currently overstated

### Defect A: group orbits are not automatically observational equivalence classes

A group action does not, by itself, imply

\[
W(\cdot\mid x)
=
W(\cdot\mid g\cdot x).
\]

Indeed, equivariance typically gives

\[
W(gA\mid gx)=W(A\mid x),
\]

which is a different assertion.

An equivariant observation can retain absolute orientation information.

You must distinguish:

1. equality of observation laws;
2. equivariance of observation laws;
3. invariance of the target;
4. invariance of the loss;
5. invariance imposed on the decision class.

These are not interchangeable.

### Defect B: the continuous gauge family is not compact

The current glossary allows a compact/discrete symmetry group, while UMT-3 introduces

\[
U(1)\times\mathbb R_+\times\mathrm{HW}.
\]

The positive scaling group and the usual noncompact Heisenberg–Weyl group do not admit normalized global Haar probability measures.

Consequently, compact-group averaging arguments cannot simply be reused.

You need separate theorem regimes:

| Group class | Appropriate machinery |
|---|---|
| Finite | Exact orbit counting and uniform averaging |
| Compact | Normalized Haar integration |
| Locally compact, noncompact | Haar measure with explicit normalization or localization assumptions |
| Noncompact nuisance transformations | Invariant statistics, explicit priors, restricted domains, or controlled approximation |
| Projective representations | Explicit cocycles and central extensions |

Also establish whether the physical action is genuinely a direct product. Noncommuting time-frequency operations may require a more structured group representation than the direct-product notation suggests.

### Defect C: measurable quotient existence is nontrivial

Set-theoretic factorization through orbit classes is not automatically a well-behaved measurable statistical experiment.

The continuous theory should explicitly establish the required:

- measurable structures;
- existence of measurable representatives where used;
- regular conditional distributions;
- measurability of decision rules;
- orbit-space regularity.

A Lean theorem about set-level factorization does not discharge these analytic obligations.

---

## 3.3 The theorem that would materially improve the unification

Prove a **quotient–decision sufficiency theorem**.

For finite experiments, let

\[
T\longrightarrow Z\longrightarrow S
\]

be a Markov chain.

Then

\[
I(T;Z\mid S)=0
\]

if and only if \(S\) preserves the posterior distribution of \(T\), almost surely.

Consequently, \(S\) preserves optimal Bayes risk for every finite decision problem concerning \(T\).

For log loss,

\[
\boxed{
R^*_{\log}(S)-R^*_{\log}(Z)
=
I(T;Z\mid S).
}
\]

This should be a root theorem in the unified DAG.

It gives the term **quotient-bounded** operational meaning: a quotient may remove nuisance structure without sacrificing task-relevant information.

---

# 4. Law II — Minimum Representation Law

## 4.1 What is mathematically genuine

Minimum-memory theory is naturally connected to the quotient law.

Suppose an encoder observes \(x\), a post-hoc query \(q\) subsequently arrives, and the decoder must return

\[
f(x,q).
\]

Define the response profile

\[
\Gamma(x)=\bigl(f(x,q)\bigr)_{q\in\mathcal Q}.
\]

For deterministic exact recovery over finite sets,

\[
\boxed{
K_{\min}
=
|\operatorname{im}\Gamma|.
}
\]

Therefore,

\[
\boxed{
b_{\min}
=
\left\lceil
\log_2|\operatorname{im}\Gamma|
\right\rceil.
}
\]

This is the cleanest possible quotient–memory theorem.

The archive must separate states with distinct required response profiles.

### Approximate extension

For a tolerance \(D\), define

\[
\mathcal A_D(x)
=
\left\{
d:
\sup_q
L\bigl(f(x,q),d(q)\bigr)
\le D
\right\}.
\]

A set of inputs \(B\) may share an archive label exactly when

\[
\bigcap_{x\in B}
\mathcal A_D(x)
\neq\varnothing.
\]

The minimum label count is then an optimization over compatible sets.

This connects naturally to:

- covering numbers;
- fractional covers;
- integrality gaps;
- block coding;
- constrained decision rules.

It is stronger than merely stating that all these objects involve compression.

---

## 4.2 Critical distinctions that must not disappear

The minimum-memory result depends on the operational model.

| Change in assumptions | Potential consequence |
|---|---|
| Worst-case risk to expected risk | Different feasible coverings |
| Deterministic to randomized decoding | Convexification of feasible decisions |
| Single-shot to asymptotic block coding | Different rate characterizations |
| Public to private randomness | Different communication and coding possibilities |
| An encoder observing \(X\) versus \(Z\) | Different achievable information |
| Independent queries versus adaptive queries | Potentially different sufficient representations |
| Exact real-valued state versus finite precision | Fundamentally different memory complexity |

A covering theorem under one regime must not silently become a universal minimum-memory theorem.

### Particularly serious issue: dimension is not bit capacity

The master object currently places finite-bit caches, Stiefel subspaces, and LoRA parameterizations in the same resource slot.

That is acceptable as typed metadata, but not as a quantitative equivalence.

One unrestricted real number can encode arbitrarily many finite binary strings through an exact mathematical encoding.

Thus,

\[
\dim U_{\mathrm{act}}=r
\]

does not imply an \(O(r)\)-bit archive.

To establish such a bridge, introduce one or more of:

- finite precision;
- bounded dynamic range;
- robustness under perturbations;
- Lipschitz encoding and decoding;
- metric entropy at resolution \(\epsilon\);
- noise-limited effective capacity.

For example, if the admissible parameter set lies in a bounded \(r\)-dimensional region, then an appropriate covering bound may give

\[
\log N(U,\|\cdot\|,\epsilon)
=
O\!\left(
r\log\frac{R}{\epsilon}
\right).
\]

This is a real bridge, provided the required regularity and approximation arguments are supplied.

---

## 4.3 The decidability phase transition requires a separate logical layer

A finite rational risk-table problem is generally a different computational object from a problem quantified over unbounded programs, infinite histories, or unrestricted real-valued functions.

For every undecidability claim, publish the following exact specification:

```text
Input representation:
Input alphabet:
Allowed numerical constants:
Representation of channels:
Representation of loss:
Representation of policies:
Finite or infinite horizon:
Exact or approximate decision:
Promise gap:
Decision language:
Reduction source:
Reduction target:
Completeness:
Soundness:
```

The supplied inventory describes some undecidability results as candidates.

**Do not market a decidability phase transition as established until both sides of that transition share an explicitly defined representation model and the reduction is complete.**

This is the difference between a genuine theorem about computation and an observation that an infinite-dimensional extension is difficult.

---

# 5. Law III — Adaptive Recovery Law

## 5.1 R304 may be your strongest independent flagship

The combination of:

- a precise archive operating point;
- zero-read and full-read performance;
- adaptive re-read complexity;
- entropy slack;
- rigidity;
- critical and noncritical regimes;

is potentially a substantial standalone information-theoretic contribution.

Its importance does not depend on whether the complete six-tuple unification succeeds.

The supplied archive identity is

\[
\Sigma_{\mathrm{KL}}^{(4)}
=
2n_{\mathrm{word}}
\left[
A(D_0-a)
+
B_{\mathrm{slope}}(D_n-b_{\mathrm{L2}})
\right]
-
2\Delta H.
\]

The reported upper bound is

\[
\Sigma_{\mathrm{KL}}^{(4)}
\le
2n_{\mathrm{word}}
\Lambda_{\mathrm{L2}}
\varepsilon_{\mathrm{arch}}
-
2\Delta H.
\]

A deep mathematical interpretation would be:

> Near-optimal compression constrains the geometry of conditional residual distributions, which in turn constrains the effectiveness of adaptive recovery.

This mechanism has real explanatory content.

---

## 5.2 The common risk surface

Define, under the precise R304 operational assumptions,

\[
D^*(b,k)
=
\inf_{\mathrm{Enc},\pi,d}
\Pr\{\widehat T\neq T\}.
\]

Then define its generalized inverse,

\[
K^*(b,\tau)
=
\inf\left\{
k:
D^*(b,k)\le \tau
\right\}.
\]

More specifically, in your archive-constrained setting one must restrict the infimum to encoders meeting both the zero-read and full-read operating-point constraints.

This is important because an encoder optimized separately for each read budget can produce an envelope that no single archive realizes.

### Quantifier warning

The following expressions are not interchangeable:

\[
\inf_{\mathrm{Enc}}
\sup_q
\inf_{\pi_q}R(\mathrm{Enc},\pi_q,q)
\]

and

\[
\sup_q
\inf_{\mathrm{Enc},\pi_q}
R(\mathrm{Enc},\pi_q,q).
\]

Likewise,

\[
\inf_{\mathrm{Enc}}\max_k D_k(\mathrm{Enc})
\]

need not equal

\[
\max_k\inf_{\mathrm{Enc}}D_k(\mathrm{Enc}).
\]

Your strongest archive laws derive their meaning from the encoder being chosen before the future demand is known.

Make those quantifiers visible on the first page of every R304 theorem.

---

## 5.3 What R304 must contribute to the unification

To turn it into a common theory rather than a standalone chapter, prove a reduction of the form

\[
\boxed{
\text{archive near-optimality}
\Longrightarrow
\text{restricted conditional experiment}
\Longrightarrow
\text{adaptive decision lower bound}.
}
\]

Each arrow should have an explicit modulus.

For example, a target bridge might be:

\[
\varepsilon_{\mathrm{arch}}
\longmapsto
\delta_{\mathrm{conditional}}
\longmapsto
\text{maximum attainable acquisition gain}.
\]

However, the first arrow must control the correct conditional law, at the correct scale, and under the archive-dependent selection mechanism.

That is precisely where an attractive informal analogy can fail.

---

# 6. Law IV — Information Acquisition Law

## 6.1 Theory B and R304 genuinely share information-theoretic machinery

The supplied Theory B result

\[
G_{\mathrm{greedy}}
\ge
\frac{k_{\mathrm{read}}}{n_{\mathrm{col}}}
\left(
O_{\mathrm{opt}}-\delta_0
\right)
\]

is structurally compatible with the same constrained-experiment framework.

For a fixed initial archive \(M\), and an adaptive transcript \(H^\pi_k\),

\[
I(T;H^\pi_k\mid M)
=
H(T\mid M)
-
H(T\mid M,H^\pi_k).
\]

Therefore, expected log-loss improvement equals the information acquired.

That is an exact theorem-level bridge between:

- archive quality;
- experiment selection;
- adaptive acquisition;
- optimal terminal prediction.

It should be the center of the unification.

---

## 6.2 The strongest common identity

Let \(F\) be the complete available observation record, and suppose the terminal information

\[
S=(M,H_k^\pi)
\]

is obtained from \(F\), possibly using independent randomness.

Then

\[
T\longrightarrow F\longrightarrow S.
\]

Under optimal log-loss prediction,

\[
\boxed{
R^*_{\log}(S)
=
R^*_{\log}(F)
+
I(T;F\mid S).
}
\]

If \(M\) is the initial archive, the chain rule additionally gives

\[
\boxed{
I(T;F\mid M)
=
I(T;H_k^\pi\mid M)
+
I(T;F\mid M,H_k^\pi).
}
\]

Interpretation:

\[
\underbrace{\text{information lost at archival time}}
_{\text{representation deficit}}
=
\underbrace{\text{information recovered through acquisition}}
_{\text{adaptive gain}}
+
\underbrace{\text{remaining unrecovered information}}
_{\text{terminal deficit}}.
\]

This is an actual mathematical conservation identity.

It is not new merely because it is applied here; it follows from standard information theory.

But it is the right common spine on which your new sharp bounds may be placed.

### Why this is stronger than the proposed tilted-KL bridge

The current bridge emphasizes:

\[
n_{\mathrm{word}}
\Lambda_{\mathrm{L2}}
\varepsilon_{\mathrm{arch}}
\leftrightarrow
\delta_0.
\]

The conservation identity instead identifies exactly what the archive and query stages are doing to the same target.

It therefore has a clearer operational interpretation.

Use both, but assign them different roles:

- **Chain-rule identity:** foundational structural bridge.
- **Tilted-KL inequality:** quantitative analytical tool.
- **R304 and Theory B sharp estimates:** specialized quantitative consequences.

---

## 6.3 The \(\sqrt{\delta}\) singularity: genuine phenomenon, premature universality claim

You report

\[
E_{R_c}(\delta)
\ge
c\sqrt{\delta}.
\]

This is potentially a sharp critical phenomenon.

But the following objects do not automatically describe the same universality class:

\[
H_{\mathrm{crit}}
=
\varepsilon_{\mathrm{arch}}^{-1/2}
\]

and

\[
E_{R_c}(\delta)
\gtrsim
\sqrt{\delta}.
\]

One is a resource scale; the other is an approximation-error scale.

Matching exponents do not establish a common mechanism.

### The referee's immediate objection

Square-root behavior appears throughout statistical mathematics because KL divergence is locally quadratic while many decision objectives vary to first order.

For a regular perturbation

\[
P_t=Q+t\nu+o(t),
\]

one often has

\[
D_{\mathrm{KL}}(P_t\|Q)
=
\frac{t^2}{2}
\sum_x\frac{\nu(x)^2}{Q(x)}
+
o(t^2),
\]

while

\[
F(P_t)-F(Q)
=
t\,DF_Q[\nu]
+
o(t).
\]

Hence

\[
F(P_t)-F(Q)
=
O(\sqrt{\delta}).
\]

This is generic local geometry, not yet evidence of a unique common law.

### The theorem that would elevate your claim

For each pillar, identify:

1. the extremal reference law \(Q_*\);
2. the admissible tangent cone;
3. the active optimization constraints;
4. the first variation of the objective;
5. the quadratic form generated by divergence;
6. the sharp leading constant.

A common local theorem could take the form

\[
\lim_{\delta\downarrow0}
\frac{
\sup_{P:\,D_{\mathrm{KL}}(P\|Q_*)\le\delta}
\left[F(P)-F(Q_*)\right]
}{
\sqrt{2\delta}
}
=
\sup_{\substack{
\nu\in\mathcal T\\
\|\nu\|_{Q_*}\le1
}}
DF_{Q_*}[\nu],
\]

under the necessary regularity and compactness assumptions.

If both R304 and Theory B reduce to the same constrained local variational principle, you would have a genuine information-geometric bridge.

If not, describe the relationship as a shared analytical technique.

---

## 6.4 The current KL bridge has four major gaps

### Gap 1: global versus conditional divergence

A bound such as

\[
D(P\|Q)\le n\Lambda\varepsilon
\]

does not imply a uniform per-coordinate conditional divergence bound of order \(\varepsilon\).

Nor does it imply such a bound at every node visited by an adaptive query algorithm.

Rare events can have very large conditional discrepancies.

### Gap 2: average versus adaptive selection

A randomly chosen coordinate and an adaptively selected coordinate need not experience the same conditional divergence.

An adaptive procedure may disproportionately select exceptional coordinates.

### Gap 3: different reference models

R304's reference structure and Theory B's conditional-product reference structure must be connected by an actual map.

The fact that both appear as arguments of KL divergence is insufficient.

### Gap 4: different decision objectives

Theory B optimizes mutual information.

R304 measures bit error.

Maximum information acquisition need not minimize zero-one error for a fixed finite experiment.

For example, start with a uniform binary target and compare two experiments:

- Experiment A reveals the target perfectly with probability \(0.4\), otherwise returns an erasure.
- Experiment B observes the target through a binary symmetric channel with crossover \(0.2\).

Then

\[
I_A=0.4\text{ bits},
\qquad
I_B=1-h_2(0.2)\approx0.2781\text{ bits}.
\]

Yet

\[
D_A=0.3,
\qquad
D_B=0.2.
\]

Maximum-information selection chooses A; minimum-error selection chooses B.

**This counterexample belongs in the Museum.**

You cannot infer an R304-optimal acquisition theorem directly from a Theory B greedy-information theorem.

You need structural assumptions or explicit conversion inequalities.

---

# 7. Law V — Robust Intervention Law

## 7.1 The strongest bridge is compatible-world decision theory

Let \(D\) be the observed record and

\[
\mathcal V(D)
\]

the model family compatible with that record.

For an action \(u\), define

\[
v_*(D)
=
\inf_{u\in U}
\sup_{F\in\mathcal V(D)}
\ell_F(u;y).
\]

This is a robust decision problem.

It connects naturally to observational indistinguishability:

> If two worlds produce the same evidence but require incompatible actions, no evidence-measurable decision rule can solve both exactly.

For each compatible world define

\[
A_F(\tau)
=
\left\{
u\in U:
\ell_F(u;y)\le\tau
\right\}.
\]

Then a robustly feasible intervention exists exactly when

\[
\boxed{
\bigcap_{F\in\mathcal V(D)} A_F(\tau)
\neq\varnothing.
}
\]

This is the same compatibility geometry that appeared in minimum-memory theory.

That is one of the most promising cross-pillar discoveries in your architecture.

---

## 7.2 A deeper common theorem: archive labels and safe actions

In archive theory, a set of worlds \(B\) may share a memory label if

\[
\bigcap_{x\in B}A_x(D)\neq\varnothing.
\]

In robust editing, a set of compatible models may share an action if

\[
\bigcap_{F\in\mathcal V(D)} A_F(\tau)
\neq\varnothing.
\]

These are mathematically identical intersection conditions.

Therefore, one can define a **decision-compatible cover**:

\[
K_\tau
=
\min\left\{
r:
\mathsf X=\bigcup_{i=1}^rB_i,\ 
\bigcap_{x\in B_i}A_x(\tau)\neq\varnothing
\right\}.
\]

This gives a direct relationship among:

- minimum memory;
- decision distinguishability;
- robust action feasibility;
- experimental resolution;
- adaptive identification.

Unlike the exponent analogy, this is a genuine structural reduction.

### Particularly promising extension

If all \(A_x(\tau)\) are convex subsets of \(\mathbb R^p\), Helly's theorem implies that an infeasible finite family has an infeasible subfamily of size at most \(p+1\).

Thus, under convexity, robust incompatibility has a finite certificate.

That leads to a meaningful connection among:

- geometric certificates;
- minimum sufficient memory;
- active experiment design;
- robust editing.

I would prioritize this bridge over attempts to force all five pillars through a single Gibbs inequality.

---

## 7.3 Your current safety cone is not generally a cone

The glossary defines

\[
\mathcal K_{\mathrm{safe}}
=
\left\{
\delta F:
(\delta F)_{\mathrm{prot}}
\ge-\tau_{\mathrm{reg}}\mathbf1
\quad\text{or}\quad
(\delta F)_{\mathrm{NL}}=0
\right\}.
\]

There are two mathematical problems.

### Problem 1: positive tolerance destroys conicity

For \(\tau_{\mathrm{reg}}>0\),

\[
x\ge-\tau_{\mathrm{reg}}
\]

does not imply

\[
\lambda x\ge-\tau_{\mathrm{reg}}
\]

for every \(\lambda\ge0\).

The feasible region is generally a translated polyhedral set, not a cone.

### Problem 2: a union need not be convex

The word “or” creates a union of feasible sets.

A union of convex sets need not be convex.

Consequently, Moreau decomposition and standard convex projection arguments cannot be applied to the displayed set without further qualification.

### Repair

If both protections are mandatory, use

\[
\mathcal S_\tau
=
\left\{
v:
A_{\mathrm{prot}}v\ge-\tau_{\mathrm{reg}}\mathbf1,\ 
A_{\mathrm{NL}}v=0
\right\}.
\]

Its recession cone is

\[
\operatorname{rec}(\mathcal S_\tau)
=
\left\{
v:
A_{\mathrm{prot}}v\ge0,\ 
A_{\mathrm{NL}}v=0
\right\}.
\]

Alternatively, homogenize:

\[
\widehat{\mathcal K}
=
\left\{
(v,s):
s\ge0,\ 
A_{\mathrm{prot}}v+s\tau_{\mathrm{reg}}\mathbf1\ge0,\
A_{\mathrm{NL}}v=0
\right\}.
\]

Then recover the original feasible set at \(s=1\).

Until repaired, this is a genuine mathematical vulnerability in the unified glossary.

---

## 7.4 Bilinear LoRA breaks naive convex unification

A LoRA update typically has the form

\[
\Delta W=BA.
\]

Even when the loss is convex in \(\Delta W\), it need not be jointly convex in \((B,A)\).

The set

\[
\{\Delta W:\operatorname{rank}(\Delta W)\le r\}
\]

is generally nonconvex.

Therefore distinguish:

1. convex ambient-space feasibility;
2. low-rank representability;
3. factorized optimization;
4. certified global optimality;
5. local numerical success.

A conic relaxation may certify a lower bound without certifying that a rank-constrained feasible update exists.

The resulting relaxation gap is scientifically interesting and should be reported explicitly.

---

## 7.5 CRI causal neuron localization needs an intervention model

Neuron localization is not automatically causal because an activation correlates with a target behavior.

A defensible causal statement needs:

- a structural or intervention model;
- explicit intervention semantics;
- an estimand;
- treatment of redundant pathways;
- controls for distributed representations;
- stability across contexts;
- identifiable limitations.

Also distinguish:

\[
\text{causal relevance under intervention}
\]

from

\[
\text{necessity},
\qquad
\text{sufficiency},
\qquad
\text{unique localization}.
\]

A neuron may have measurable causal influence while being neither necessary nor sufficient.

Do not claim a solved causal localization theory merely because editing identified useful coordinates.

---

# 8. AGY-1, conformal discovery and the physical validation layer

## 8.1 AGY-1 is not yet another fundamental law

Hierarchical Mondrian conformal prediction provides a statistical coverage mechanism under suitable assumptions.

It is naturally a specialization of decision reliability, but it is not automatically equivalent to:

- minimax robustness;
- worst-case safety;
- open-set identifiability;
- discovery of previously unseen physical classes.

For a fixed group \(g\), a typical target is

\[
\Pr\{Y\in\widehat C(X)\mid G=g\}
\ge1-\alpha.
\]

Such a statement requires the applicable exchangeability or alternative calibration assumptions.

It does not imply that every unknown class will be detected.

### Required separation

| Claim | Required evidence |
|---|---|
| Marginal coverage | Appropriate conformal theorem |
| Group-conditional coverage | Valid group-calibration construction |
| Simultaneous hierarchical coverage | Explicit multiplicity or joint guarantee |
| Unknown-class detection | Separate alternative-distribution analysis |
| Discovery quality | Discovery-specific performance metrics |
| Streaming validity | Sequential validity or drift assumptions |

Adaptive group selection, hierarchy construction, and reuse of calibration data each need explicit treatment.

---

## 8.2 Hardware deconfounding

A physical identification claim must specify what is identifiable under the acquisition design.

Suppose transmitter identity and receiver identity are perfectly confounded in the data.

Then high held-out accuracy may reflect receiver artifacts rather than transmitter information.

No architectural quotient alone resolves a dataset with insufficient counterfactual variation.

Your evidence hierarchy should be:

1. analytic identifiability under an explicit generative model;
2. synthetic positive and negative controls;
3. receiver-swapped physical acquisition;
4. session-disjoint evaluation;
5. hardware-disjoint evaluation;
6. prospective, preregistered shielded OTA evaluation.

The supplied blueprint correctly marks fresh OTA work as pending.

Keep that distinction prominent.

---

## 8.3 Exact hard-gate identity is not behavioral non-regression in general

An ideal algebraic hard gate can establish

\[
h_{\mathrm{gated}}=h_{\mathrm{base}}
\]

on the bypass path.

This implies equality of downstream outputs when the remaining computation and state are identical.

However, deployment-level byte equality additionally depends on:

- execution order;
- dtype;
- numerical kernels;
- KV-cache state;
- tokenizer behavior;
- model configuration;
- random-number state;
- batching;
- backend determinism.

Distinguish four claims:

| Claim | Meaning |
|---|---|
| `ALGEBRAIC_BYPASS_IDENTITY` | Equality in the mathematical model |
| `IMPLEMENTATION_PATH_IDENTITY` | Same execution path and state |
| `BITWISE_EQUALITY_TESTED` | Exact equality on declared test cases |
| `DISTRIBUTIONAL_NONREGRESSION` | Statistical evidence on a declared population |

Do not collapse these into one statement.

The same applies to a CPU-only validation when the complete base weights were not loaded.

A GA release is a software milestone, not an automatic scientific validation milestone.

---

# 9. Cross-pillar bridge audit

## 9.1 Which bridges are genuinely mathematical?

| Bridge | Current assessment | Necessary next theorem |
|---|---|---|
| Group quotient → fiber sufficiency | **Strong** | Measurable and decision-theoretic extension |
| Fiber sufficiency → minimum memory | **Strong** | Exact and approximate compatible-cover theorem |
| Minimum memory → robust editing | **Strong but underdeveloped** | Decision-compatible cover and finite obstruction theorem |
| Archive → adaptive acquisition | **Strong** | Conditional information conservation |
| R304 → Theory B | **Promising but incomplete** | Archive-induced conditional experiment comparison |
| Theory B → R304 bit-error guarantees | **Not automatic** | Loss-specific conversion under explicit conditions |
| Gibbs KL → all five laws | **Overstated** | Distinguish common analytical tool from derivation |
| Critical exponents across pillars | **Analogical at present** | Common tangent-cone variational theorem |
| Continuous gauge → finite caches | **Promising** | Quantitative discretization and stability theorem |
| Conic editing → bilinear LoRA | **Incomplete** | Exactness conditions or relaxation-gap theorem |
| AGY conformal → robust safety | **Limited** | Coverage-to-risk theorem under specified assumptions |
| Lean identities → deployed Qwen behavior | **Weak without refinement** | Implementation correspondence and empirical validation |

---

## 9.2 The genuine common variational engine

I would not make Donsker–Varadhan duality the sole master engine.

It is one important component of a larger decision-theoretic structure.

The more defensible hierarchy is:

\[
\boxed{
\text{statistical experiment}
\longrightarrow
\text{admissible information}
\longrightarrow
\text{feasible decision}
\longrightarrow
\text{optimal risk}.
}
\]

This supports three complementary mathematical engines.

### Engine A — Information order

If one observation \(S_2\) is obtainable from another observation \(S_1\) by a target-independent stochastic transformation, then \(S_2\) cannot improve optimal Bayes risk.

This is the Blackwell-information perspective.

### Engine B — Variational uncertainty

For a reference law \(Q\),

\[
D(P\|Q)
=
\sup_f
\left\{
\mathbb E_P[f]
-
\log\mathbb E_Q[e^f]
\right\}
\]

under appropriate assumptions.

This supports stability bounds, rare-event analysis, and conditional experiment comparisons.

### Engine C — Decision compatibility

For a transcript \(h\),

\[
\bigcap_{x\in\mathcal V(h)}A_x(\tau)
\neq\varnothing
\]

characterizes robust terminal feasibility.

This supports archive covers, experimental identification, and robust editing.

Together these are a much more credible mathematical foundation than treating every component as an application of one inequality.

---

# 10. The strongest proposed master theorem

I recommend formalizing a finite theorem first.

## Theorem U — Finite quotient–archive–acquisition–decision theorem

Let:

- \(\mathsf X\) be a finite nonempty state space;
- \(\mathcal Q\) a finite query set;
- \(\mathcal A\) a finite nonempty action set;
- \(L(x,q,a)\) a loss function;
- \(D\) a fixed tolerance;
- \(E:\mathsf X\to[M]\) an archive;
- \(\pi\) an admissible deterministic adaptive acquisition policy;
- \(H^\pi(x,q)\) its terminal transcript.

For each state-query pair, define

\[
A_{x,q}(D)
=
\left\{
a\in\mathcal A:
L(x,q,a)\le D
\right\}.
\]

For a reachable terminal record \((m,h,q)\), define

\[
B_{m,h,q}
=
\left\{
x:
E(x)=m,\
H^\pi(x,q)=h
\right\}.
\]

Then a decoder achieving worst-case loss at most \(D\) exists if and only if

\[
\boxed{
\forall(m,h,q)\text{ reachable},\qquad
\bigcap_{x\in B_{m,h,q}}
A_{x,q}(D)
\neq\varnothing.
}
\]

Consequently, the minimum feasible archive size with acquisition budget \(k\) is

\[
\boxed{
M^*(D,k)
=
\min_{E,\pi:\operatorname{depth}(\pi)\le k}
|\operatorname{im}E|
}
\]

subject to the intersection condition above.

This is a precise universal finite operational theorem.

### Specializations

- **Quotient law:** observationally equivalent states must admit a common action.
- **Exact memory law:** without re-reads and with singleton action sets, archive labels correspond to distinct response profiles.
- **Adaptive recovery:** experiments refine archive fibers until they become compatible.
- **Robust intervention:** the terminal action must be safe across all remaining compatible worlds.
- **Acquisition optimization:** policies can be compared through their induced terminal decision risk.

The information-acquisition law then enters through a second theorem family for stochastic experiments and expected loss.

### Honest novelty assessment

The finite compatibility equivalence is elementary.

Its purpose is not to establish originality by itself.

Its purpose is to ensure that the difficult new theorems are organized around an exact common operational problem.

The potentially important original contributions are the sharp memory, query, approximation, and intervention bounds that follow under additional assumptions.

---

# 11. Formal verification: what “5/5 CI green” must and must not mean

Your proposed Lean status discipline is a good start.

However, the number of passing CI targets is not a measure of the mathematical fraction verified.

A theorem may have:

- a verified algebraic rearrangement;
- an unverified probabilistic construction;
- an unverified concentration argument;
- an unverified asymptotic passage;
- an unverified application to the physical model.

All bundled under a single theorem ID.

That is too coarse.

## Recommended verification taxonomy

| Status | Meaning |
|---|---|
| `KERNEL_VERIFIED_FULL` | Complete published statement checked by the Lean kernel |
| `KERNEL_VERIFIED_REDUCTION` | Main statement reduced to explicitly listed hypotheses |
| `KERNEL_VERIFIED_LEMMA` | Supporting result only |
| `EXACT_CERTIFICATE_VERIFIED` | Finite certificate checked by an exact verifier |
| `RIGOROUS_INTERVAL_VERIFIED` | Certified numerical enclosure with rounding guarantees |
| `NUMERICAL_REPRODUCED` | Numerical experiment reproduced |
| `MANUSCRIPT_PROOF` | Written proof without full formal verification |
| `CONJECTURE` | Precise unresolved statement |
| `OPEN_FRONTIER` | Open research direction |
| `REFUTED` | A conforming counterexample is available |
| `EMPIRICAL_OFFLINE` | Historical or offline empirical evaluation |
| `EMPIRICAL_PROSPECTIVE` | Prospective evaluation under declared protocol |

### Each theorem page should contain

```yaml
theorem_id: P2-L2-11d
statement_hash: ...
status: MANUSCRIPT_PROOF

assumptions:
  - ...
quantifier_order:
  - ...
conclusion: ...

formal_components:
  - theorem: ...
    role: supporting_lemma
    status: KERNEL_VERIFIED_LEMMA

unformalized_components:
  - ...

certificate:
  type: exact_finite_instance
  coverage: ...

source_commit: ...
dependencies: [...]
counterexamples_to_relaxations: [...]
```

The distinction between verified reductions and full theorems is essential to external credibility.

---

# 12. Recommended Wikipedia-style repository

```text
EM-FloatFormer/
├── README.md
├── START_HERE.md
├── RESEARCH_MAP.md
├── CLAIMS_LEDGER.yaml
├── CITATION.cff
├── CHANGELOG.md
│
├── foundations/
│   ├── master_object.md
│   ├── typed_experiments.md
│   ├── decision_value.md
│   ├── quantifier_registry.md
│   ├── notation.md
│   └── verification_taxonomy.md
│
├── laws/
│   ├── 01_observable_quotient/
│   ├── 02_minimum_representation/
│   ├── 03_adaptive_recovery/
│   ├── 04_information_acquisition/
│   └── 05_robust_intervention/
│
├── bridges/
│   ├── quotient_to_sufficiency/
│   ├── sufficiency_to_memory/
│   ├── archive_to_acquisition/
│   ├── conditional_kl_transfer/
│   ├── compatibility_to_editing/
│   ├── continuous_to_finite/
│   └── bridge_status_matrix.md
│
├── pillars/
│   ├── theory_a/
│   ├── r304/
│   ├── theory_b_1780/
│   ├── umt/
│   ├── m01/
│   ├── agy1/
│   └── qwen_em/
│
├── theorem_graph/
│   ├── nodes.json
│   ├── edges.json
│   ├── graph.svg
│   └── verify_dependencies.py
│
├── museum/
│   ├── INDEX.md
│   ├── counterexamples/
│   ├── false_conjectures/
│   ├── failed_bridge_attempts/
│   ├── numerical_pathologies/
│   └── assumption_necessity/
│
├── open_challenges/
│   ├── README.md
│   ├── PROTOCOL.md
│   ├── CHALLENGE_LOCK.json
│   ├── OC01/
│   ├── OC02/
│   ├── OC03/
│   ├── OC04/
│   └── OC05/
│
├── formal/
│   ├── lean-toolchain
│   ├── lakefile.toml
│   ├── lake-manifest.json
│   ├── EMFF/
│   └── verification_manifest.json
│
├── certificates/
│   ├── exact/
│   ├── interval/
│   ├── numerical/
│   └── independent_checkers/
│
├── experiments/
│   ├── synthetic/
│   ├── historical_offline/
│   ├── prospective/
│   ├── hardware_disjoint/
│   └── preregistration/
│
└── releases/
    ├── v4.0/
    └── v5.0-GA/
```

### The theorem DAG must distinguish edge types

Use typed edges:

```text
PROVES
SPECIALIZES
REDUCES_TO
USES_LEMMA
QUANTITATIVELY_TRANSFERS
NUMERICALLY_SUPPORTS
MOTIVATES
ANALOGOUS_TO
REFUTES
```

Only the first five should appear in the formal mathematical dependency graph.

In particular, never allow

```text
ANALOGOUS_TO
```

to be rendered visually as a proof dependency.

---

# PART II — THREE FLAGSHIP ONE-SENTENCE STATEMENTS

The following candidates are intentionally different in scope.

They are mathematically defensible formulations under explicit assumptions. They should not be advertised as novel unified theorems until their corresponding formal statements, proofs, and novelty assessments are complete.

---

## Candidate A — The operational compatibility theorem

**Recommended primary mathematical headline.**

### English

> For a finite decision problem with bounded memory and adaptive observations, a worst-case loss tolerance is attainable if and only if every reachable terminal transcript admits an action satisfying that tolerance simultaneously for all states consistent with the transcript.

### 中文

> 对于具有有限记忆与自适应观测的有限决策问题，给定的最坏情形损失容限可达，当且仅当每个可达终端记录都存在一个对所有与该记录相容的状态同时满足该容限的决策。

### Mathematical kernel

\[
\boxed{
\exists d:\sup_x L(x,d(H(x)))\le D
\iff
\forall h\in\operatorname{im}H,\
\bigcap_{x:H(x)=h}A_x(D)\neq\varnothing.
}
\]

**Strength:** Broadest exact connection between quotient, memory, adaptive recovery, and robust editing.

**Limitation:** It is a foundational characterization, not itself a sharp asymptotic result.

---

## Candidate B — The information-deficit conservation law

**Recommended information-theoretic headline.**

### English

> When an archive and its adaptive transcript are generated from a complete observation record, the target information discarded by the archive equals the information recovered through acquisition plus the information still missing at termination.

### 中文

> 当存档及其自适应查询记录均由完整观测记录生成时，存档所丢失的目标信息恰等于查询所恢复的信息与终止时仍未恢复的信息之和。

### Mathematical kernel

\[
\boxed{
I(T;F\mid M)
=
I(T;H^\pi\mid M)
+
I(T;F\mid M,H^\pi).
}
\]

Assumption:

\[
I(T;H^\pi\mid F,M)=0.
\]

**Strength:** Exceptionally clear bridge between memory and adaptive information acquisition.

**Limitation:** This is a standard chain-rule consequence. The original research contribution must be expressed through sharp bounds on its terms, not through the identity alone.

---

## Candidate C — The minimum decision-sufficient representation theorem

**Recommended compressed flagship for Theory A and the quotient program.**

### English

> For deterministic finite-state post-hoc decision problems without additional observations, the minimum archive size at a prescribed worst-case tolerance equals the smallest cover of the state space by sets admitting a common feasible response to every query.

### 中文

> 对于不允许额外观测的有限状态确定性事后决策问题，在给定最坏情形损失容限下，最小存档规模等于覆盖整个状态空间所需的最少相容状态集数，其中每个状态集对每项查询均允许一个共同可行的回答。

### Mathematical kernel

\[
\boxed{
K^*(D)
=
\min
\left\{
|\mathcal B|:
\bigcup_{B\in\mathcal B}B=\mathsf X,\
\forall B\in\mathcal B,\forall q,\
\bigcap_{x\in B}A_{x,q}(D)\neq\varnothing
\right\}.
}
\]

**Strength:** Exact, operationally meaningful, and extensible to robust intervention geometry.

**Limitation:** Does not automatically cover probabilistic approximate coding, continuous sources, or adaptive acquisitions.

---

## Recommended repository-level research thesis

This is not a theorem and should not be labeled one.

### English

> We study how observational symmetries, finite memory, adaptive acquisition, and intervention constraints jointly determine the attainable risk of a statistical decision system.

### 中文

> 我们研究观测对称性、有限记忆、自适应信息获取与干预约束如何共同决定统计决策系统的可达风险。

I would use this sentence directly beneath the project title.

It is stronger scientifically than an unsupported claim of a universal law of intelligence.

---

# PART III — TOP FIVE OPEN CHALLENGE CARDS

## 13. First, eliminate the phrase “zero-contamination” as an unconditional promise

A public GitHub repository cannot prove that a model has never encountered a theorem, an equivalent formulation, a related manuscript, or a prior solution.

Even an unpublished challenge may overlap with independent mathematical work.

The defensible standard is:

\[
\boxed{
\text{prospectively frozen, contamination-audited,
independently checkable research challenges}.
}
\]

Distinguish three benchmark regimes.

| Track | Description |
|---|---|
| `PUBLIC_OPEN` | Public research problems, no contamination claim |
| `PROSPECTIVE_BLIND` | Statements frozen and withheld until a declared evaluation window |
| `FRESH_INSTANCE` | Newly generated instances derived from a public mathematical family, with generation rules frozen in advance |

For genuinely open mathematics, public availability is often desirable.

A proof remains valuable even when the statement is public.

The primary benchmark objective should be **new valid mathematical progress**, not merely model-ranking performance.

---

## 14. Shared challenge-card specification

Every challenge should use the same directory structure.

```text
OCxx/
├── README.md
├── CARD.yaml
├── STATEMENT.md
├── DEFINITIONS.md
├── KNOWN_RESULTS.md
├── DEAD_ENDS.md
├── ACCEPTANCE.md
├── NOVELTY_AUDIT.md
├── references.bib
│
├── lean/
│   ├── Definitions.lean
│   ├── KnownResults.lean
│   ├── Target.lean
│   └── Submission.lean
│
├── python/
│   ├── reference.py
│   ├── checker.py
│   ├── certificate_schema.json
│   └── tests/
│
├── fixtures/
│   ├── positive/
│   ├── negative/
│   └── boundary/
│
└── manifest.json
```

### Canonical metadata

```yaml
schema_version: "1.0"
challenge_id: OCxx
title: ...
status: DRAFT_REQUIRES_FREEZE

origin:
  project: EM-FloatFormer
  theorem_ids: []
  source_commit: null

classification:
  type: theorem_or_counterexample
  domain: ...
  novelty_status: unreviewed

scope:
  finite: false
  asymptotic: false
  deterministic: false
  randomized: false

units:
  entropy: nats
  logarithm: natural

statement:
  formal_target: ...
  quantifier_order: []
  assumptions: []
  conclusion: ...

known_results:
  independently_verified: []
  manuscript_reported: []

acceptance:
  full_proof: true
  formal_counterexample: true
  finite_witness_only: false
  numerical_evidence_only: false

toolchain:
  lean: "4.36.0"
  mathlib_commit: null
  python: null

contamination:
  mode: PROSPECTIVE_BLIND
  freeze_date: null
  first_disclosure: null
  prior_public_overlap: []

evaluation:
  independent_review_required: true
  checker_commit: null
```

### Global Lean acceptance criteria

1. Exact frozen target statement.
2. Pinned Lean 4.36.0 environment and dependency revisions.
3. Clean rebuild from a fresh checkout.
4. No `sorry`, `admit`, or unresolved proof placeholders.
5. No newly introduced unapproved axioms.
6. Transitive axiom audit, with the declared standard foundational allowance.
7. No modification of the target statement, definitions, or trusted checker.
8. No unchecked external numerical oracle.
9. Compiled computation shortcuts such as `native_decide` require an explicitly declared trust policy or separate kernel-replayable evidence.
10. Independent mathematical review of the correspondence between Lean definitions and the English statement.

### Global Python acceptance criteria

Python may establish finite claims using:

- integers;
- exact rational arithmetic;
- exact polynomial certificates;
- independently verified rational interval bounds;
- explicitly certified transcendental enclosures.

Python floating-point output alone is never an accepted proof of a strict mathematical inequality.

For asymptotic theorems, Python can validate supporting certificates but cannot establish a universal asymptotic conclusion by finite sampling.

---

# OC01 — Archive recovery without column caps

## Title

**Does unrestricted adaptive re-reading obey the critical-band recovery law?**

### Classification

```yaml
challenge_id: OC01
origin: R304-L2
source_ids:
  - T2.1b
  - T2.2c
type: asymptotic_theorem_or_counterexample
priority: 1
```

### Why this should be your flagship challenge

This attacks a structural restriction in a reported sharp theorem, rather than asking a model to reproduce a known derivation.

It asks whether the existing recovery law describes the intrinsic cost of adaptive acquisition or the cost of a restricted policy class.

That is a substantial mathematical distinction.

---

## Precise target

Import the exact R304-L2 definitions of:

\[
\varepsilon_{\mathrm{arch}},\quad
\tau_{\mathrm{L2}},\quad
K^*_{\mathrm{unres}},\quad
\mathcal U_{\mathrm{L2}},
\]

including the original critical-midband parameter domain \(\mathscr M_{\mathrm{crit}}\).

Let \(\Pi_{\mathrm{unres}}\) be the original admissible query-policy class with the additional pairing and per-column multiplicity restrictions removed, while retaining all other operational assumptions.

Resolve:

\[
\boxed{
\exists c,C,\varepsilon_0>0,\
\forall(\varepsilon,\tau)\in\mathscr M_{\mathrm{crit}},
\quad
0<\varepsilon<\varepsilon_0
\Longrightarrow
c\,\mathcal U_{\mathrm{L2}}(\varepsilon,\tau)
\le
K^*_{\mathrm{unres}}(\varepsilon,\tau)
\le
C\,\mathcal U_{\mathrm{L2}}(\varepsilon,\tau).
}
\]

If the source manuscript already proves the upper bound for the unrestricted class, make the lower bound alone the formal target.

### Important freeze condition

The supplied excerpt does not reproduce the actual formula for \(\mathcal U_{\mathrm{L2}}\), the critical-midband domain, or the complete quantifier order in the definition of \(K^*\).

**Do not publish this card until those definitions are imported verbatim into the standalone challenge package.**

An invented substitute would benchmark the wrong problem.

---

## Reported known results

From your inventory:

- Noncritical regime:

\[
K^*
=
\Theta_\gamma
\left(
\varepsilon^{-1}
\ln\frac1\varepsilon
\right).
\]

- Full-band matching under paired-tree restrictions.
- Full-band matching under a per-word column-multiplicity restriction

\[
\text{multiplicity}\le C_0 k_{\mathrm{read}}.
\]

- Unrestricted critical-midband closure remains open.

These are project-reported results, pending independent verification.

---

## Dead ends and invalid shortcuts

### DE-01 — Marginal averaging does not handle adaptive concentration

From

\[
\frac1n\sum_{i=1}^nd_i\le\epsilon
\]

one cannot conclude

\[
d_{J}\le\epsilon
\]

for an adaptively selected \(J\).

Example:

\[
d_1=n\epsilon,
\qquad
d_2=\cdots=d_n=0.
\]

An admissible selection rule that locates coordinate \(1\) sees the entire exceptional discrepancy.

This refutes the inference, not the challenge conjecture.

### DE-02 — Restricted lower bounds do not transfer automatically

If

\[
\Pi_{\mathrm{cap}}\subseteq\Pi_{\mathrm{unres}},
\]

then

\[
K^*_{\mathrm{unres}}
\le
K^*_{\mathrm{cap}}.
\]

A restricted-class lower bound therefore gives no unrestricted-class lower bound by set inclusion alone.

### DE-03 — Finite numerical agreement does not prove uniform critical scaling

Agreement at a large finite range of \((n,\varepsilon,\tau)\) leaves the asymptotic quantifiers unresolved.

---

## Lean acceptance target

The frozen definitions should expose a target structurally equivalent to:

```lean
def CriticalRecoveryStatement : Prop :=
  ∃ c C ε₀ : ℝ,
    0 < c ∧
    0 < C ∧
    0 < ε₀ ∧
    ∀ ε τ : ℝ,
      CriticalMidband ε τ →
      0 < ε →
      ε < ε₀ →
      c * U_L2 ε τ ≤ KUnrestricted ε τ ∧
      KUnrestricted ε τ ≤ C * U_L2 ε τ
```

Accepted outcomes:

```lean
theorem solve :
    CriticalRecoveryStatement := ...
```

or

```lean
theorem refute :
    ¬ CriticalRecoveryStatement := ...
```

The actual formalization must correctly handle infeasible budgets, integer-valued read costs, and the source manuscript's asymptotic conventions.

### Python acceptance

Python may accept supporting certificates containing:

```json
{
  "bank_length": 0,
  "archive_mapping": [],
  "public_randomness_distribution": [],
  "decision_trees": [],
  "exact_error_zero_read": {},
  "exact_error_full_read": {},
  "exact_error_k_read": {},
  "maximum_depth": 0,
  "multiplicity_profile": []
}
```

The checker must independently recompute:

- archive cardinality;
- admissibility;
- decision-tree causality;
- no prohibited cross-target caching;
- maximum path length;
- exact error probabilities;
- declared multiplicities.

A finite policy is accepted as a finite witness, not as an asymptotic refutation unless accompanied by a verified infinite-family argument.

---

# OC02 — The greedy-information critical constant

## Title

**Does the product-experiment greedy ratio equal the critical perturbation threshold?**

### Classification

```yaml
challenge_id: OC02
origin: Theory-B-1780
source_ids:
  - P3-TB-RC
  - TB-OPEN-1
type: universal_identity_or_counterexample
priority: 2
```

---

## Precise target

Freeze a source-compatible Theory B parameter instance

\[
\theta=(m,n,k,p_{\mathrm{prior}},\ldots).
\]

For an experiment \(P\), let

\[
O(P)
\]

denote optimal adaptive information acquisition and

\[
G(P)
\]

the value of the specified greedy policy.

The exact tie-breaking convention must be included.

For the conditional-product class \(\mathfrak P_0(\theta)\), define the source-compatible ratio

\[
R_{\mathrm{greedy}}(\theta)
=
\inf_{\substack{
P\in\mathfrak P_0(\theta)\\
O(P)>0
}}
\frac{G(P)}{O(P)}.
\]

Define the perturbation envelope, when consistent with the source definitions, by

\[
E_\alpha(\delta;\theta)
=
\sup_{\substack{
P\in\mathfrak P(\theta)\\
\delta_0(P)\le\delta
}}
[\alpha O(P)-G(P)]_+.
\]

Define

\[
R_c(\theta)
=
\sup\left\{
\alpha\ge0:
\exists C,\delta_*>0,\
\forall 0<\delta<\delta_*,
\
E_\alpha(\delta;\theta)\le C\delta
\right\}.
\]

Resolve:

\[
\boxed{
R_{\mathrm{greedy}}(\theta)=R_c(\theta)
}
\]

for the remaining source-defined open parameter regimes, prioritizing

\[
m\ge4,
\qquad
k_{\mathrm{read}}\ge4.
\]

The supplied open-problem inventory is truncated, so the final parameter manifest must be checked against the complete Theory B manuscript.

---

## Reported known results

Your inventory reports:

\[
G(P)
\ge
\frac{k}{n}
\bigl(O(P)-\delta_0(P)\bigr).
\]

Under the displayed compatible definitions, this would imply

\[
R_c\ge\frac{k}{n}.
\]

Also, because the zero-perturbation class is included in every positive perturbation budget,

\[
R_c\le R_{\mathrm{greedy}}.
\]

Consequently, the natural sandwich is

\[
\boxed{
\frac{k}{n}
\le
R_c
\le
R_{\mathrm{greedy}}
\le1.
}
\]

Your inventory additionally reports equality in several special regimes:

- \(k_{\mathrm{read}}\le3\);
- \(m=2\);
- \(m=3,\ k_{\mathrm{read}}=4\);
- specified low-line configurations;
- specified four-read rotation-group configurations.

The precise scope of each must be imported from its original theorem.

---

## Dead ends and invalid shortcuts

### DE-01 — Continuity is insufficient

A function with

\[
E(\delta)=\sqrt{\delta}
\]

is continuous at zero but not bounded by \(C\delta\) near zero.

Thus, proving

\[
E_\alpha(\delta)\to0
\]

does not establish the linear perturbation law.

### DE-02 — A generic KL stability estimate is insufficient

A bound of order

\[
O(\sqrt{\delta})
\]

does not establish the required \(O(\delta)\) control.

### DE-03 — Greedy tie-breaking cannot be ignored

Adaptive greedy selection can change discontinuously when two candidate columns have equal information value.

A perturbation argument that silently assumes a uniform positive gap between all greedy candidates must explicitly include that assumption or handle the degeneracy.

### DE-04 — Finite-grid equality is not universal equality

Even complete agreement on a large discretized channel family fails to establish equality over arbitrary admissible channels without a certified approximation argument.

---

## Lean acceptance

```lean
def CriticalRatioEquality : Prop :=
  ∀ θ : Parameters,
    OpenRegime θ →
    RGreedy θ = RCritical θ
```

Accepted outcomes:

```lean
theorem solve :
    CriticalRatioEquality := ...
```

or

```lean
theorem refute :
    ¬ CriticalRatioEquality := ...
```

### Python counterexample requirements

A valid finite experiment must include:

```json
{
  "prior": [],
  "channel_alphabets": [],
  "joint_distribution": [],
  "reference_product_distribution": [],
  "greedy_tie_rule": "",
  "greedy_tree": {},
  "optimal_tree": {},
  "information_intervals": {},
  "kl_interval": {}
}
```

The checker must verify:

- probability normalization and positivity assumptions;
- product-reference construction;
- row-ratio restrictions, if applicable;
- every greedy choice at every reached history;
- optimal value by exhaustive dynamic programming or a separate exact optimality certificate;
- certified log and entropy enclosures.

A single perturbed finite instance does not generally establish a strict separation between \(R_c\) and \(R_{\mathrm{greedy}}\). The counterexample must establish the required limiting or uniform obstruction.

---

# OC03 — Convergence versus oscillation of the finite-length archive residual

## Title

**Does the normalized finite-length R304 residual converge?**

### Classification

```yaml
challenge_id: OC03
origin: R304-L2
source_ids:
  - T3.2b
type: asymptotic_dichotomy
priority: 3
```

---

## Precise target

Let

\[
R_n
\]

be the exact normalized finite-length residual from R304-L2, with the original normalization and finite-block optimization problem.

Determine which of the following is true.

### Outcome A — Convergence

\[
\boxed{
\exists L\in\mathbb R,\
\lim_{n\to\infty} R_n=L.
}
\]

### Outcome B — Persistent oscillation

\[
\boxed{
\liminf_{n\to\infty}R_n
<
\limsup_{n\to\infty}R_n.
}
\]

Because the reported sequence is bounded, these alternatives are exhaustive.

### Stronger bonus target

In the convergent case, identify \(L\) through a closed-form expression or a certified approximation scheme.

In the oscillatory case, characterize the accumulation set or provide explicit separating subsequences.

The excerpt does not reproduce the definition of \(R_n\). It must be frozen verbatim before publication.

---

## Reported known bounds

For all finite lengths:

\[
-9\le R_n\le2.7.
\]

The reported asymptotic band is

\[
[-2.156,-1.4963138306].
\]

If the `FK` band is indeed a bound on the residual's liminf and limsup in the source normalization, the formal known-results file should state

\[
-2.156
\le
\liminf R_n
\le
\limsup R_n
\le
-1.4963138306.
\]

Confirm that identification from the source before locking the card.

---

## Dead ends and invalid shortcuts

### DE-01 — Boundedness does not imply convergence

\[
R_n=(-1)^n
\]

is bounded but does not converge.

### DE-02 — Vanishing one-step increments do not imply convergence

\[
R_n=\sin(\log n)
\]

has

\[
R_{n+1}-R_n\to0
\]

but does not converge.

### DE-03 — First-order subadditivity does not settle a second-order residual

A leading-order limit, such as convergence of \(a_n/n\), need not imply convergence of a separately normalized remainder.

### DE-04 — Regression is not an asymptotic certificate

A numerical fit to

\[
L+\frac{c_1}{n}+\frac{c_2}{n^2}
\]

cannot exclude logarithmic, arithmetic, or subsequence-dependent fluctuations.

---

## Lean acceptance

```lean
def ResidualConverges : Prop :=
  ∃ L : ℝ,
    Filter.Tendsto residual
      Filter.atTop
      (nhds L)
```

Accepted convergence proof:

```lean
theorem solve :
    ResidualConverges := ...
```

Accepted oscillation proof:

```lean
theorem refute :
    ¬ ResidualConverges := ...
```

A stronger accepted oscillation certificate may provide strictly increasing subsequences \(u,v\) and explicit constants \(a<b\) such that

\[
R_{u_j}\le a<b\le R_{v_j}
\]

for all sufficiently large \(j\).

### Python acceptance

Python may validate finite-block certificates:

```json
{
  "n": 0,
  "optimization_certificate": {},
  "leading_term_interval": {},
  "residual_interval": {},
  "normalization_id": "",
  "rounding_certificate": {}
}
```

For a full asymptotic award, finite certificates must be accompanied by a verified argument extending to all required block lengths.

---

# OC04 — Quantitative archive-to-information transfer under adaptive selection

## Title

**How much conditional dependence can an adaptive policy expose from a nearly product archive-conditioned experiment?**

### Classification

```yaml
challenge_id: OC04
origin: NEW_CROSS_PILLAR_PROPOSAL
related_pillars:
  - R304-L2
  - Theory-B-1780
type: sharp_constant_problem
priority: 4
```

This is a newly proposed bridge problem, not a claim that your manuscripts already list it as open. It requires a literature and internal-proof audit before release.

Unlike OC01–OC03, its finite mathematical specification can be defined independently of the missing manuscript details.

---

## Exact experiment class

Fix integers

\[
n\ge2,\qquad 2\le k\le n,
\]

and a likelihood-ratio bound

\[
L>1.
\]

Let \(T\) be binary with uniform prior.

Let

\[
Z=(Z_1,\dots,Z_n)\in\{0,1\}^n.
\]

Let \(P\) be any strictly positive joint law satisfying

\[
L^{-1}
\le
\frac{P(Z_i=z\mid T=0)}
{P(Z_i=z\mid T=1)}
\le L
\]

for every coordinate \(i\) and symbol \(z\).

Define the conditional-product reference law

\[
Q(t,z)
=
P_T(t)
\prod_{i=1}^n
P(Z_i=z_i\mid T=t).
\]

An admissible deterministic policy \(\pi\) reads exactly \(k\) distinct coordinates, with each next coordinate determined by the previously observed indices and values.

Let \(H^\pi\) be the complete query transcript.

Define

\[
\delta(P)=D(P\|Q).
\]

Define the adaptive acquisition-value discrepancy

\[
\Delta_\pi(P)
=
\left|
I_P(T;H^\pi)
-
I_Q(T;H^\pi)
\right|.
\]

Finally define

\[
\mathcal E_{n,k,L}(\delta)
=
\sup_{\substack{
P,\pi\text{ admissible}\\
\delta(P)\le\delta
}}
\Delta_\pi(P).
\]

---

## Precise research target

Determine the sharp small-dependence modulus

\[
\boxed{
C_{n,k,L}
=
\limsup_{\delta\downarrow0}
\frac{\mathcal E_{n,k,L}(\delta)}
{\sqrt{2\delta}}.
}
\]

Full resolution requires:

1. deciding whether the limsup is a limit;
2. characterizing the sharp constant;
3. identifying whether adaptive policies improve that constant relative to nonadaptive policies.

Define the nonadaptive counterpart

\[
C^{\mathrm{na}}_{n,k,L}
\]

by restricting policies to fixed coordinate subsets.

Resolve:

\[
\boxed{
C_{n,k,L}
\stackrel{?}{=}
C^{\mathrm{na}}_{n,k,L}.
}
\]

If general resolution is too broad for the first release, freeze the smallest nontrivial adaptive instance:

\[
(n,k,L)=(3,2,2).
\]

---

## Starting bounds

These are derivable baseline bounds for the proposed formulation, not assertions about the state of the literature.

By data processing,

\[
D(P_{T,H^\pi}\|Q_{T,H^\pi})
\le\delta.
\]

Write

\[
\imath_Q(t,h)
=
\log\frac{Q(t,h)}{Q_T(t)Q_H(h)}.
\]

Because a transcript contains \(k\) distinct reads and the reference experiment is conditionally independent,

\[
|\imath_Q(t,h)|\le k\log L.
\]

Since \(P_T=Q_T\),

\[
I_P(T;H^\pi)-I_Q(T;H^\pi)
=
(\mathbb E_P-\mathbb E_Q)[\imath_Q]
+
D(P_{T,H^\pi}\|Q_{T,H^\pi})
-
D(P_{H^\pi}\|Q_{H^\pi}).
\]

Using Pinsker's inequality and data processing gives

\[
\boxed{
\mathcal E_{n,k,L}(\delta)
\le
k\log L\,\sqrt{2\delta}+\delta.
}
\]

Thus,

\[
\boxed{
0\le
C^{\mathrm{na}}_{n,k,L}
\le
C_{n,k,L}
\le
k\log L.
}
\]

The difficult question is sharpness under the conditional-marginal constraints defining \(Q\).

---

## Dead ends and invalid shortcuts

### DE-01 — Transcript KL does not directly equal information-value discrepancy

In general,

\[
D(P_{T,H}\|Q_{T,H})
\neq
|I_P(T;H)-I_Q(T;H)|.
\]

A separate comparison argument is required.

### DE-02 — Arbitrary KL perturbations violate the reference construction

Here \(Q\) is built from the conditional marginals of \(P\).

A proposed perturbation that changes those marginals without rebuilding \(Q\) may establish a result for a different experiment class.

### DE-03 — One read cannot witness the desired dependence effect

For \(k=1\), the selected coordinate is fixed before any response.

Because the conditional one-coordinate marginals agree,

\[
P_{T,H}=Q_{T,H}.
\]

Consequently,

\[
\mathcal E_{n,1,L}(\delta)=0.
\]

This is an exact boundary case and should be included in the test fixtures.

### DE-04 — Full acquisition removes the adaptive-versus-nonadaptive distinction

When \(k=n\), the complete transcript contains all coordinate values, up to an invertible record of their order.

Thus the two acquisition classes have the same information values for this objective.

---

## Lean acceptance

The frozen package should define:

```lean
structure Experiment (n : ℕ) where
  joint : JointPMF n
  positive : StrictlyPositive joint
  targetUniform : UniformBinaryTarget joint
```

and expose:

```lean
def AdaptiveConstant
    (n k : ℕ) (L : ℝ) : ℝ := ...

def NonadaptiveConstant
    (n k : ℕ) (L : ℝ) : ℝ := ...
```

The focused target is:

```lean
def FocusedEquality : Prop :=
  AdaptiveConstant 3 2 2 =
  NonadaptiveConstant 3 2 2
```

Accepted:

- a proof of equality;
- a proof of strict separation;
- a stronger general theorem implying either;
- certified sharp constants with proof that no larger value is possible.

### Python acceptance

The checker must independently:

1. read rational conditional distributions;
2. construct the reference \(Q\);
3. verify the ratio cap;
4. enumerate all admissible two-read policies;
5. compute rationally certified entropy and divergence enclosures;
6. verify any proposed finite separation witness.

A finite discrepancy does not establish separation of limiting sharp constants without a certified asymptotic argument.

### Why this is a particularly good model challenge

It tests whether a model can move beyond textbook KL continuity and handle:

- endogenous product references;
- adaptive experiment geometry;
- constrained perturbations;
- sharp constants;
- policy-class comparisons.

It directly tests whether the claimed R304–Theory B bridge contains genuine mathematics.

---

# OC05 — Robust low-rank intervention versus convex feasibility

## Title

**What is the exact rank cost of a robustly feasible matrix intervention?**

### Classification

```yaml
challenge_id: OC05
origin: NEW_CROSS_PILLAR_PROPOSAL
related_pillars:
  - M01
  - Theory-A
  - UMT-1
type: extremal_matrix_geometry
priority: 5
```

This is also a newly proposed standalone formulation. Its novelty and relationship to established matrix-rank and semidefinite optimization results must be audited before publication.

---

## Exact experiment class

Let

\[
X\in\mathbb R^{d_1\times d_2}
\]

be an intervention matrix.

Let

\[
u_i\in\mathbb R^{d_1},\qquad
v_i\in\mathbb R^{d_2},
\]

and let the admissible response constraints be

\[
a_i\le u_i^\top Xv_i\le b_i,
\qquad i=1,\dots,m.
\]

All data are rational.

Define the feasible set

\[
\mathcal F
=
\left\{
X:
a_i\le u_i^\top Xv_i\le b_i,\
i=1,\dots,m
\right\}.
\]

Assume

\[
\mathcal F\neq\varnothing.
\]

Define the minimum feasible rank

\[
r^*(\mathcal F)
=
\min_{X\in\mathcal F}\operatorname{rank}(X).
\]

Define its worst-case value

\[
\boxed{
\rho(m;d_1,d_2)
=
\sup_{\mathcal F\neq\varnothing}
r^*(\mathcal F),
}
\]

where the supremum ranges over all rational input instances of the displayed form.

---

## Precise research target

Determine the exact function

\[
\boxed{
\rho(m;d_1,d_2).
}
\]

The first isolated conjecture to audit and potentially publish is

\[
\boxed{
\rho(m;d_1,d_2)
\stackrel{?}{=}
\min\left\{
d_1,d_2,
\max\left\{
r\in\mathbb N:
\frac{r(r+1)}2\le m
\right\}
\right\}.
}
\]

This candidate should not be announced as open without checking the relevant rank-reduction and matrix-completion literature.

The formulation captures a physically meaningful distinction: linear feasibility of a requested intervention does not guarantee feasibility under a specified LoRA rank.

---

## Starting bounds

Let

\[
d=\min(d_1,d_2).
\]

A trivial upper bound is

\[
\rho(m;d_1,d_2)\le d.
\]

A stronger elementary upper bound is

\[
\boxed{
\rho(m;d_1,d_2)\le\min(d,m).
}
\]

To see this, start from any feasible \(X\) and project its output onto

\[
U=\operatorname{span}\{u_1,\dots,u_m\}.
\]

The matrix

\[
X'=P_U X
\]

preserves every measurement and has rank at most \(m\).

A simple lower bound comes from forcing an identity submatrix of size \(r\) through \(r^2\) coordinate measurements:

\[
\rho(m;d_1,d_2)
\ge
\min(d,\lfloor\sqrt m\rfloor).
\]

In fact, a stronger triangular construction uses only

\[
\frac{r(r+1)}2
\]

measurements:

\[
X_{ii}=1,\qquad
X_{ij}=0\quad(i>j)
\]

on an \(r\times r\) submatrix.

That submatrix is upper triangular with unit diagonal, hence has rank \(r\).

Therefore,

\[
\boxed{
\min\left\{
d,
\left\lfloor\frac{\sqrt{8m+1}-1}{2}\right\rfloor
\right\}
\le
\rho(m;d_1,d_2)
\le
\min(d,m).
}
\]

These are baseline derivations for the card, not claims of best-known literature bounds.

---

## Dead ends and invalid shortcuts

### DE-01 — Convex feasibility does not imply rank-one feasibility

Force the leading \(2\times2\) entries to satisfy

\[
X_{11}=1,\qquad
X_{21}=0,\qquad
X_{22}=1.
\]

Then the leading block has the form

\[
\begin{pmatrix}
1 & *\\
0 & 1
\end{pmatrix}.
\]

Its determinant is \(1\).

Thus every feasible matrix has rank at least two, despite the constraints being linear and feasible.

### DE-02 — Averaging feasible rank-\(r\) matrices may increase rank

For example,

\[
X_1=
\begin{pmatrix}
1&0\\
0&0
\end{pmatrix},
\qquad
X_2=
\begin{pmatrix}
0&0\\
0&1
\end{pmatrix}.
\]

Each has rank one, while their average has rank two.

### DE-03 — PSD rank bounds cannot be imported without checking the lifting

A rectangular matrix intervention is not automatically a positive semidefinite decision variable.

A lifted formulation must preserve feasibility, measurement count, and the relevant notion of rank.

### DE-04 — Numerical factorization failure is not infeasibility

Failure of gradient descent to find

\[
X=BA
\]

does not certify that no such factorization satisfies the constraints.

---

## Lean acceptance

The frozen theorem should quantify over arbitrary dimensions and rational measurement data while allowing real-valued feasible matrices.

```lean
def RankBoundStatement : Prop :=
  ∀ d₁ d₂ m : ℕ,
    ∀ I : RationalMeasurementInstance d₁ d₂ m,
      Feasible I →
      ∃ X : RealMatrix d₁ d₂,
        Satisfies I X ∧
        Matrix.rank X ≤ triangularBound m
```

The exact natural-number and matrix-library encodings should be established by the maintainers before release.

To establish the proposed equality, combine a universal upper bound with the matching lower-bound construction.

### Python acceptance

Accepted finite witnesses include:

- exact rational feasible matrices;
- exact matrix ranks;
- exact nonzero minors;
- explicit factorization certificates;
- exact infeasibility certificates for rank-constrained polynomial systems.

Example:

```json
{
  "d1": 3,
  "d2": 3,
  "measurements": [
    {
      "u": ["1", "0", "0"],
      "v": ["1", "0", "0"],
      "lower": "1",
      "upper": "1"
    }
  ],
  "feasible_matrix": [],
  "rank_certificate": {},
  "lower_bound_certificate": {}
}
```

For rank-infeasibility claims, accept a formally checked algebraic contradiction or a certified semialgebraic infeasibility proof.

A numerical optimizer's failure is never sufficient.

---

## Important qualification on OC05

The displayed candidate upper bound is closely related to classical rank-reduction phenomena. It may be obtainable by established results or short adaptations.

That is precisely why the novelty audit is mandatory.

If the formulation is already settled, retain it as a **calibration challenge**, publish the resolution, and replace the open slot with a genuinely unresolved M01-specific extension involving additional source-defined robust or factorization constraints.

Do not inflate a known theorem into an artificial open problem.

---

# 15. Challenge portfolio assessment

| Challenge | Scientific significance | Formalization difficulty | Primary skill tested | Release readiness |
|---|---:|---:|---|---|
| OC01: unrestricted archive recovery | Very high | Very high | Sharp adaptive lower bounds | Requires source-definition import |
| OC02: greedy critical constant | Very high | Very high | Extremal information geometry | Requires complete open-regime inventory |
| OC03: finite-length residual | High | High | Asymptotic analysis | Requires exact residual definition |
| OC04: adaptive dependence modulus | High | High | Cross-pillar transfer and sharp constants | Standalone specification; novelty audit required |
| OC05: low-rank intervention | Medium–high | Medium–high | Matrix geometry and certified optimization | Standalone specification; novelty audit essential |

The first three are closely tied to your declared research frontiers.

The last two are proposed independent benchmark formulations designed to test whether the unification produces new mathematical questions.

**Do not advertise all five as independently confirmed open problems yet.**

---

# 16. Benchmark scoring protocol

Do not reduce a research challenge to a binary solved/unsolved leaderboard.

Use a hierarchy of mathematically meaningful outcomes.

| Grade | Achievement |
|---|---|
| `R0` | No accepted progress |
| `R1` | Correct reproduction of a known lemma |
| `R2` | New exact finite witness or verified counterexample to a subsidiary claim |
| `R3` | New verified special case |
| `R4` | New verified bound materially improving the frozen baseline |
| `R5` | Complete proof or refutation of the frozen target |
| `R5+` | Complete resolution plus a stronger independently verified generalization |

For each submission, record separately:

```yaml
result_grade: R4
mathematical_review: accepted
formal_verification: full
novelty_review: pending

model_identity: undisclosed_or_declared
human_intervention: declared
external_tools: declared
prior_solution_access: declared
evaluation_window: ...
compute_reporting: optional
```

### Track separation

Use at least four tracks:

1. **Autonomous model proof**
2. **Model with mathematical tools**
3. **Human–model collaboration**
4. **Human-only reference solution**

Do not require labs to disclose proprietary model internals.

Require sufficient methodological disclosure to support the scientific meaning of the result.

---

# 17. Negative Results & Counterexamples Museum

This may become one of the most valuable parts of the repository.

I would give it the same editorial status as the positive theorem collection.

## Initial exhibits

| Exhibit ID | Refuted inference | Mathematical mechanism |
|---|---|---|
| M-001 | Equivariance implies nuisance invariance | Group action does not imply equality of observation laws |
| M-002 | Matching group orbits imply matching target decisions | Target may be covariant rather than invariant |
| M-003 | Finite parameter dimension implies finite bit capacity | Unrestricted real precision |
| M-004 | Higher mutual information implies lower bit error | Erasure versus crossover experiment |
| M-005 | Small average KL controls every adaptive history | Rare-event concentration |
| M-006 | Restricted-policy lower bounds transfer to unrestricted policies | Reversed feasible-set inclusion |
| M-007 | Continuity implies linear perturbation stability | Square-root modulus |
| M-008 | A positive-slack safety region is a cone | Failure of positive homogeneity |
| M-009 | A union of convex safe regions is convex | Disjunctive feasibility |
| M-010 | Convex intervention feasibility implies LoRA feasibility | Rank obstruction |
| M-011 | Bounded finite-length residual implies convergence | Oscillating sequence |
| M-012 | Vanishing increments imply convergence | \(\sin(\log n)\) |
| M-013 | Marginal conformal coverage implies unknown-class detection | Coverage does not imply separation |
| M-014 | Algebraic bypass identity implies universal deployment byte equality | Implementation-state mismatch |
| M-015 | Numerical solver failure proves infeasibility | Local optimization failure |
| M-016 | Two square-root exponents imply one universality class | Different tangent geometries |

### Exhibit template

```markdown
# M-004 — Information is not bit accuracy

## False statement

## Exact assumptions

## Smallest known counterexample

## Independent calculation

## Lean theorem or exact certificate

## Which proposed proof step fails?

## Weakest currently known repair

## Related laws

## Related open challenges
```

The most scientifically persuasive exhibits are not external textbooks' counterexamples.

They are **your own abandoned conjectures, failed proof strategies, and restrictions that turned out to be mathematically necessary**.

Those demonstrate real research maturity.

---

# 18. What must be completed before contacting research leads

## P0 — Mathematical correctness blockers

- [ ] Repair the safety-cone definition.
- [ ] Separate compact from noncompact gauge assumptions.
- [ ] Publish complete operational quantifiers for each law.
- [ ] Establish the observation/archive/readout information flow.
- [ ] Distinguish full formal proofs from verified supporting lemmas.
- [ ] Import the full definitions of the declared open problems.
- [ ] Complete an independent novelty audit of newly proposed problems.

## P1 — Scientific credibility blockers

- [ ] Produce a theorem-level bridge status matrix.
- [ ] Publish one exact quotient–memory–decision theorem.
- [ ] Publish the archive information conservation identity and its hypotheses.
- [ ] Document why Theory B does not automatically solve R304 bit recovery.
- [ ] Publish at least ten exact negative-result exhibits.
- [ ] Remove local filesystem dependencies from public provenance.
- [ ] Freeze source files under immutable repository revisions.

## P2 — Benchmark readiness

- [ ] Publish replayable challenge packages.
- [ ] Pin Lean and dependency revisions.
- [ ] Verify all positive, negative, and boundary fixtures.
- [ ] Test independent clean-room builds.
- [ ] Establish a submission and adjudication protocol.
- [ ] Separate public research challenges from blind evaluation instances.
- [ ] Publish precise known-result provenance for each card.

## P3 — Empirical positioning

- [ ] Clearly label offline versus prospective RF results.
- [ ] State whether complete model weights were loaded.
- [ ] State the actual execution hardware.
- [ ] Separate symbolic gate identity from tested numerical behavior.
- [ ] Publish leakage and hardware-confounding controls.
- [ ] Preserve pending experiment status even after software GA.

---

# PART IV — PEER-LEVEL OUTREACH BRIEF

## Recommended subject line

**Open problems in adaptive information acquisition and minimum-memory inference**

## Email — ready for use after challenge freeze

**Dear [Name],**

We are releasing EM-FloatFormer, an open research repository on resource-constrained statistical inference, covering minimum-memory representations, adaptive re-reading, greedy information acquisition, and robust parameter interventions.

The repository includes an interlinked theorem index, Lean 4 formalizations, independently replayable finite certificates, and a counterexample collection documenting failed conjectures and necessary assumptions.

We have also prepared five research challenges, including unrestricted adaptive recovery near a critical archive regime and the relationship between greedy-information approximation ratios and perturbation thresholds. Each challenge specifies its assumptions, known bounds, and proof or counterexample acceptance criteria.

We would welcome an evaluation by your strongest available mathematical reasoning systems. Complete resolutions, improved bounds, verified counterexamples, and corrections to our formulations would all be valuable.

Repository: [URL]  
Challenges: [URL/open_challenges]  
Verification protocol: [URL/PROTOCOL.md]

We are happy to coordinate a prospective evaluation and independent mathematical review.

**Best regards,**  
[Name]  
[Affiliation / Contact]

*Approximately 145 words, excluding subject line.*

---

# Final strategic recommendation

Keep the title:

# **Mechanics of Quotient-Bounded Physical Intelligence**

But add the mathematical subtitle:

## **Statistical Experiments under Symmetry, Memory, Acquisition, and Intervention Constraints**

Then organize the public research claim into three levels.

### Level 1 — Established foundations

- Observable equivalence and sufficiency.
- Decision-compatible representations.
- Information conservation under archival compression and acquisition.
- Robust action feasibility.

### Level 2 — Original quantitative results

- Minimum-memory characterizations.
- R304 adaptive recovery scaling.
- Theory B approximation and criticality.
- Gauge-dependent finite-resource bounds.
- M01 intervention and experiment-design guarantees.

Every result should carry its actual verification status.

### Level 3 — Open unification program

- Sharp archive-to-acquisition transfer.
- Common local information geometry.
- Continuous-to-finite resource approximation.
- Decision-compatible memory and intervention complexity.
- Computational transitions under precisely specified representations.
- Prospective physical validation.

Do not conflate the third level with the first two.

---

## My final assessment

If I were reviewing this project for a serious research venue, the most convincing contribution would not be the sheer number of theorems, the number of Lean targets, the model parameter count, or the breadth of the terminology.

It would be the demonstration that several apparently different resource questions admit the same operational formulation:

\[
\boxed{
\begin{gathered}
\text{Which states must be distinguished?}\\[2pt]
\text{How much memory preserves those distinctions?}\\[2pt]
\text{How many observations can restore lost distinctions?}\\[2pt]
\text{Which acquisition strategies recover them efficiently?}\\[2pt]
\text{Which actions remain valid when distinctions are unresolved?}
\end{gathered}
}
\]

That is an intellectually coherent research program.

The most important next step is to prove at least one **nontrivial quantitative transfer theorem** across pillars—one whose conclusion would not have been accessible from either pillar in isolation.

Until then, call the project a unified mathematical framework with five quantitative laws and explicitly identified open bridges.

**A rigorous framework containing genuinely difficult theorems and honestly documented gaps is substantially more impressive than a purported universal theorem held together by notation.**
