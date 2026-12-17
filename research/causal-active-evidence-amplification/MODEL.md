# Finite controlled evidence and shared decisions

All alphabets and the horizon are finite. There is no rotation, autonomous clock or asymptotic premise. A history is evaluated at one specified cut. We first allow perfect recall *after* that cut. Section 5 and [the resource results](RESOURCES.md) address physical restrictions.

## 1. Order of events

Nature fixes an index $i$ before any controller coins. In a known plant $i=h$ is a legitimately observed old history. In a family $i=(e,h)$ where $e$ is an environment label hidden even at loading. A deterministic loader writes $k=f(h)$ and loses the rest of the old record. For a single proposed cell $C$ the continuation must use **one** policy for all $i$ in the cell. The common policy can be designed with knowledge of the family, including its labels, but it cannot read the realized hidden index. If $e$ is announced before loading, one may compile $f_e$ and each continuation separately.

The physical state starts from $\mu_i$ on $S$. At public date $t=1,\ldots,T$ the controller chooses $a_t\in A_t$, then receives $o_t\in O_t$ from

$$
K_{i,t}(o_t,s_t\mid s_{t-1},a_t).
$$

All rows are stochastic. After the last measurement $(Q,Y)$ is drawn from $L_i(q,y\mid s_T)$. Only $Q$ is shown. The controller reports $d\in D$, incurring a common $\ell(q,y,d)\in[0,1]$. The hidden state may include the physical past, an earlier exogenous target, a resource ledger or action-dependent outcomes. Menus and alphabet labels are common, including the meaning of each report. A deterministic menu restriction depending on a public prefix can be included when explicitly specified. Default formulas use full menus. State-dependent legality that the agent cannot observe must be enforced separately. Scores that depend on past actions or on a hidden parameter have to be included in the outcome or modeled separately. No conclusion follows from omitting a priced coordinate.

The expectation integrates physical noise, problem generation, and declared coins. An adversarial late question fixed before the run can be included among the indices with a deterministic reveal. A finite class of adaptive question rules can also be put in $e$, with the actual rule hidden. Giving the question to the experimenter before probing is a different protocol.

For complete action word $w$ and receipt word $u$ define the interventional table

$$
P_i^w(u,q,y)=
\sum_{s_0,\ldots,s_T}
\mu_i(s_0)\left[\prod_{t=1}^{T}
K_{i,t}(u_t,s_t\mid s_{t-1},w_t)\right] L_i(q,y\mid s_T).
$$

Each $P_i^w$ has mass one. The law of a receipt prefix depends only on the corresponding action prefix. Conditioning observational data on a controller having chosen $w$ can violate this equality by selection. A causal family of such tables also defines a finite physical realization. Use prefix masses to sample the next receipt by conditional probability, remember the realized prefixes in the **plant**, then draw $(q,y)$ conditional on them. Zero denominators may be filled arbitrarily. Nothing forces the agent to see the plant's record.

Write $R_i(\pi)$ for expected loss and $v_i=\min_\pi R_i(\pi)$ for a comparator that knows $i$ but follows the declared physical interface. Regret of a common policy is $\max_i(R_i(\pi)-v_i)$. A different quantity is the increase $V_K-V_H$ in worst-case **absolute** risk between a $K$-label controller and a full-history controller, neither informed of $e$. Neither is automatically a hardware, time or energy measurement.

## 2. What joint prediction proves

For a deterministic tree $\pi$, the word $f_\pi(u)$ it plays is defined even on impossible receipts by following its table. Its $t$-th action depends only on $u_{<t}$. Its terminal decision is $d_\pi(u,q)$. Multiplying the kernels gives the exact identity

$$
R_i(\pi)=\sum_{u,q,y}P_i^{f_\pi(u)}(u,q,y)\,
\ell(q,y,d_\pi(u,q)).
\tag{1}
$$

The same substitution gives the entire realized trace law, including the chosen actions. The selected rows sum to one by causal sampling. Conditional on a random tape independent of the plant the identity applies to the resulting deterministic tree. Then average. Joint equality for every fixed word is therefore sufficient for **every** common feedback experiment to have identical laws. Necessity for this predictive requirement follows by forcing each fixed word. Cross-world correlations between unperformed experiments are unnecessary. There cannot be a counterexample under these hypotheses.

If all histories have the same legal continuation class, any optimal continuation for one is then simultaneously optimal for all. Equality is unnecessary for a fixed decision task. For example, a common perfect measurement can coexist with a second sensor that reveals the history and has no decision value. For predictive state updating, the next receipt probabilities agree by marginalization. Conditional suffix tables agree after each common action and positive-probability receipt by division. This gives a recursive quotient at public dates. It says nothing yet about embedding its edges into a physical write graph.

**A small physical check.** Draw four independent fair bits $R,B,Z,U$. Reveal $R$, allow action $a$, then return $(C,U\oplus ah)$ where $C=B$ if $a=R$ and $C=Z$ otherwise. A late fair bit $q$ requests $B\oplus q$. Each fixed experiment has identical full joint law across $h=0,1$. The unobserved pair of second coordinates for actions 0 and 1 would agree with probability 1 or 0 respectively. One common policy $a=R$ has zero loss. See `joint_equality_oracle`.

## 3. An exact criterion from the controlled kernels

Take a proposed cell $C$ and component ceilings $b_i$. There is no history label among the inputs of the decision maker. For a nonnegative price vector $\lambda$ start a table $x_{i,s}=\lambda_i\mu_i(s)$. Define

$$
(U_{t,a,o}x)_{i,s'}=\sum_s x_{i,s} K_{i,t}(o,s'\mid s,a),
\quad
c_i(s,q,d)=\sum_y L_i(q,y\mid s)\ell(q,y,d).
$$

Subprobabilities are kept unnormalized, so no posterior is needed on impossible branches. Back up the scalars

$$
B_{T+1}(x)=\sum_q\min_d\sum_{i,s}x_{i,s}c_i(s,q,d),
\qquad B_t(x)=\min_a\sum_o B_{t+1}(U_{t,a,o}x).
\tag{2}
$$

The minimum over actions is **outside** the receipt sum. The minimum over reports is **inside** the late-question sum. Put $V_C(\lambda)=B_1(\lambda\mu)$.

**Theorem 1.** With perfect recall after the cut and arbitrary private randomization, the ceilings are simultaneously attainable exactly when

$$
V_C(\lambda)\le\lambda\cdot b\qquad\text{for every }\lambda\ge0 .
\tag{3}
$$

The optimal worst excess over a vector $b$ equals
$\max_{\lambda\in\Delta(C)}[V_C(\lambda)-\lambda\cdot b]$.
If $b_i=v_i$, one common **deterministic** optimum exists precisely when

$$
V_C(\mathbf 1)=\sum_{i\in C}V_C(\mathbf e_i).
\tag{4}
$$

These statements permit nonzero individual risks.

**Proof.** By induction (2) is the minimum price-weighted risk of a deterministic continuation. At the last date one can separately attain the minima for each question. For an earlier action, any continuation must pay at least the sum of successor minima, and one can attach each minimizing subtree to that receipt. This proves attainment too.

The randomized risk set is the convex hull $F$ of the finitely many pure risk vectors. Preselecting a tree implements a point of that hull. Equivalently, under perfect recall draw each action proportionally to the weights of selected trees consistent with the recorded actions along the observed path. For any fixed transcript, its likelihood given those actions is common to all consistent trees, even with an unknown environment. It cancels. The local draw construction uses private coins and the visible transcript. It needs no hidden model label.

Necessity follows by averaging a feasible risk vector. If the compact convex hull misses $\{r:r\le b\}$, the two sets have closest points $r,z$ with $z_i=\min(r_i,b_i)$. Existence follows by minimizing the continuous squared distance to this lower orthant over $F$. The nonzero vector $\lambda=r-z$ is nonnegative. Differentiating the squared distance from $z$ along the segment from $r$ to any $r'\in F$ yields $\lambda\cdot(r'-r)\ge0$. Also $\lambda\cdot z=\lambda\cdot b$. Hence every feasible vector has price at least $\lambda\cdot b+\|\lambda\|^2$, contradicting (3). Shifting $b$ by a common scalar and using homogeneity gives the minimax formula. Finally every pure loss is at least $v_i=V_C(\mathbf e_i)$. Equality of the sum is equivalent to simultaneous equality of all components. A minimum in (2) is attained by a tree. This proves (4).

**Finite implementation.** The continuum in (3) does not require a grid. For each visible action and receipt prefix $p$ let $x_p$ be the controller's realization weight, initially 1. Put $x_{p,a}\ge0$ with $\sum_a x_{p,a}=x_p$, and copy $x_{p,a,o}=x_{p,a}$ to *each* receipt. At a terminal prefix $p=(w,u)$ impose $\sum_d x_{p,q,d}=x_p$ for each $q$. Use the constraints

$$
\sum_{w,u,q,y,d}P_i^w(u,q,y)\ell(q,y,d)x_{(w,u),q,d}\le b_i.
$$

These are linear and polynomial in the explicit history tree. Divide by a positive parent weight to implement the behavioral probabilities. At a zero parent any legal row suffices. Conversely multiplying action probabilities gives this flow. Binary flows implement deterministic policies. This does not claim polynomial complexity in a compact description of the plant.

The Lean statements `bellman_common_iff` and `thresholds_iff` in [Sharing.lean](Sharing.lean) and [DecisionDual.lean](DecisionDual.lean) respectively give the exact common optimum and general threshold criteria for finite action, receipt, question, state and report types. [Sharing.lean](Sharing.lean) also proves `joint_shared_optimum` directly from equality of the physical trace tables.

The alternative rational implementation `Model.minimax` uses (2) to find a best response to a prior. It solves a restricted problem over the risk columns found so far by rational vertex intersections in context dimension. If the best response at the restricted worst prior has the same price as the restricted optimum, this prior and the reconstructed mixture certify equality. Otherwise the response is a new column. Finiteness gives termination. At a minimizing extreme point with $s$ positive probabilities and one free value coordinate, the sum constraint and at least $s$ tight component inequalities are needed, so $s\le |C|$. This justifies the small support search. There is no bound ruling out exponentially many improving columns.

## 4. Known versus hidden environments and old labels

For known $e$ use just its own $h$ indices. For a single uniform controller over hidden $e$, an old cell $H_k$ contributes the entire set $\{(e,h):h\in H_k,\ (e,h)\text{ possible}\}$. Apply (3) **once** to that set with one continuation. For deterministic loading, independent continuation tables by label and common ceilings, mark the old subsets passing (3). These form a downward closed family. A $K$-label realization exists exactly when at most $K$ passing subsets cover all old histories. Assign overlap arbitrarily. If a label has a restricted write neighborhood, its assigned subset must use that neighborhood. The cover can be solved over subsets of histories. It requires no enumeration of policies. Cross-label sharing of work registers requires additional joint constraints.

As an example, let $h,e\in\{0,1\}$, choose an independent uniform $B\in\mathbb Z/4$, observe $C=B+2h+e$, and answer $B+q$ after a late query $q$. A single old label gives risk $1/2$ if $e$ is public and $3/4$ when $e$ is hidden. With $h$ retained and $e$ hidden the risk is $1/2$. The informed optimum is zero. All claims follow from the number of equiprobable offsets left by the stated interface, with a uniform guess attaining the corresponding worst risk. Thus the memory increment is $1/4$ and informed regret is $3/4$. With no observations and target $e$ alone, within-environment joint variation in $h$ is zero and the memory increment is zero, yet hidden-model regret is $1/2$.

## 5. Where physical memory and writes enter

For a deterministic bounded controller, take layer registers $M_t$, common physical action bits $A_{t,m,a}$ selecting one action in each row, and update bits $W_{t,m,a,o,m'}$ choosing one permitted destination for the named receipt. The old label, when still available, must be part of the register or an explicitly priced separate wire. Use a common report table $D_{m,q,d}$. Let $p_{i,t,m,s}$ be the plant probability of state $s$ and held label $m$ in index $i$. Initialize from the old write and $\mu_i$. Propagate

$$
p_{i,t+1,m',s'}=
\sum_{m,s,a,o} p_{i,t,m,s} A_{t,m,a}
  K_{i,t}(o,s'\mid s,a) W_{t,m,a,o,m'} .
$$

Terminal risk is $\sum_{m,s,q,d}p_{i,T+1,m,s}D_{m,q,d}c_i(s,q,d)$. All one-hot variables must be tied across the indices that use the same physical row. A product $z=px$ with $0\le p\le1$ and binary $x$ is equivalent to $0\le z\le p$, $z\le x$, $z\ge p+x-1$. Apply twice to triple products. This gives an exact finite mixed integer linear feasibility test. Induction proves both directions by reading off the selected rows. Assume every installed row has a legal completion, or impose rules only on reachable rows explicitly. A charge for each positive-probability write must hold pathwise if that is the contract. Tracking a ledger in the scorer does not provide a new observation. With fresh private lotteries the same forward identities use stochastic rows and exact products, giving a polynomial feasibility system, generally nonconvex. Replacing products by the binary linearization after relaxing the bits is not exact. A retained random seed permits mixtures of complete tables with the specified support limit.

Separate bounds on the number of labels and on writable edges are genuine restrictions. A feasibility conclusion about a single cut with perfect subsequent recall does not imply that the same labels can be maintained through a whole stream.

## 6. Limiting cases

* **Universal prediction.** Requiring identical realized trace laws for all tests gives exactly the open-loop joint equivalence in Section 2. For testing equality on a compact finite plant, combine contexts as disjoint hidden blocks. Start with the span of the terminal $(q,y)$ likelihood columns. At successive earlier dates take the span of $K_{t,a,o}v$ over legal actions, receipts and a basis of the next span. By linearity these spaces are exactly the spans of all open-loop trace likelihoods. Two initial rows agree on every trace iff their difference annihilates the initial span. The rank is bounded by the hidden dimension, but rank is not a count of finite memory labels.
* **All decision differences.** Choose a default report for each question and a default action per date. At the leaf let $b$ be the loss column of the default report table and $D$ the span of the differences from changing one question's report. At an earlier step set $b'=\sum_o K_{a_0,o}b$. The next difference span is generated by $\sum_o K_{a,o}b-b'$ and $K_{a,o}v$ for all $a,o$ and basis vectors $v\in D$. Any policy subtracts the default by these terms. Conversely a root action change with default children gives the first generator and changing just one child of a fixed root gives the second, by linear combinations. Thus the span tests equality of *all policy regret functions* with no tree enumeration. Each normalized initial row gives a linear risk on pure plans. Equal pairwise differences make the entire risk functions differ by a constant, which cancels in regret. This can be stronger than sharing one optimum. The projections of unnormalized successor rows on the next difference basis are computable from the current difference coordinates. Normalizing a posterior additionally needs the branch mass.
* **Function compression.** At zero measurement horizon, for deterministic answers, full question support and zero-one loss, zero error requires a common answer at every question. Each cell consists of equal answer vectors and the minimum free label count is the number of distinct vectors. With partial question supports require agreement only where both impose a value. Then graph coloring is exact because compatible deterministic values glue per question. Under general losses without measurements, ask for a common minimizer per question. Beyond that case the future physical experiments couple questions through a single strategy.

## 7. A compact audit without unrolling even the open words

[spans.py](spans.py) implements the tests above directly on a finite controlled kernel. It keeps disjoint context-state blocks and first discovers the reachable layers under the union of permitted controls. For an explicit matrix of such a layer, $K_{a,o}v$ sums over the successor state. Write $\bar K_a=\sum_o K_{a,o}$. Project a basis onto the initial rows to check equality across the cell. The following table specifies every test.

| Output | Terminal columns | What is propagated |
|---|---|---|
| `joint` | All individual $(q,y)$ likelihoods | Span of every $K_{a,o}v$ |
| `visible` | Question likelihoods | Same, retaining the entire receipt word |
| `fixed_target` | All $(q,y)$ likelihoods | Span of every $\bar K_a v$ |
| `fixed_scores` | Default absolute loss and individual report contrasts | Use $\bar K_a$ for the default, $K_{a,o}$ for the contrasts, then take their joint span |
| `adaptive_default` | Default absolute loss alone | Default and action differences of Section 6 with no terminal contrasts |
| `adaptive_scores` | Default and report contrasts | Default and full difference space of Section 6 |
| `adaptive_regrets` | Same as previous | Only the final difference space is tested against initial rows |
| `target_invariant` | Each $(q,y)$ likelihood separately | Test that **each** initial row annihilates all its action differences |
| `default_invariant` | Default absolute loss alone | Same within-row test for the default |

Here $\bar K_a v$ sums over observations while fixing one action. For the fixed-score row the unconditional default for a particular word is the product of the corresponding averaged kernels acting on its terminal column. Changing one answer at one particular visible atom contributes the product of the individual $K_{a,o}$ applied to a single report contrast. All decoder costs are a sum of the default and these changes. Conversely each such change is a difference of two decoder costs for the same word, and the default itself is an allowed decoder. This proves equality of the spans. The other tests follow from Section 6 and linearity. For the invariant tests a within-context change needs to vanish, as opposed to two contexts merely having equal changes. In particular a model with a varying target may share *all* predictive laws with another model that varies in exactly the same way.

Each basis has at most the number of reachable context-state pairs at its layer. Gaussian elimination on the propagated columns therefore takes a polynomial number of arithmetic operations in the explicit time-indexed physical input. The code retains original independent columns and uses echelon copies just to remove dependence. This is a test of equality of all indicated functions. Existence of only one shared optimum is a weaker demand and uses Theorem 1.

**Stress test.** The oracle includes an 80-date binary process. In context $i$ the initial state is $s=i$. Before the last date draw a fresh fair bit $r$, report $o=s\oplus i\oplus r$, and set $s'=s\oplus a\oplus r$. At the last date take $r=0$. The late question asks for $s_{\rm end}\oplus i\oplus q$. The logical coordinate $s\oplus i$ removes the context from the evolution, so all open joint laws coincide. The previous receipt and previous action determine the logical state going into the last date. The last action can therefore force either final logical bit. The target is not invariant even though all $2^{80}$ fixed words give it a common marginal. The compact audit checks both facts. On 12 smaller controlled models a separate oracle tests the same flags against all 24,576 complete policies, including every terminal answer table.
