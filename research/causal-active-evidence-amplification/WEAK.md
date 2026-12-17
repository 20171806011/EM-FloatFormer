# Can all fixed experiments have the same decision scores and still need different feedback?

Yes, even for two histories, with an exact boundary depending only on the loss table. This note gives the boundary, a sharp quantitative bound, and the exact worst two-history regret for a fixed controlled receipt law. The basic order of moves and $P_i^w(u,q,y)$ are in [MODEL.md](MODEL.md).

## 1. Which summary is being compared?

* Full joint prediction preserves every $P_i^w(u,q,y)$. By (1) this suffices for feedback. A pointwise posterior $P_i^w(y\mid u,q)$ together with the **joint** visible marginal $P_i^w(u,q)$ is the very same data up to null events. Calling this a weak summary would be an error.
* Separate prediction keeps the target law and the receipt law. This can even include the distribution of the posterior vector **without its receipt label**. It can discard the pairing needed to decode. The shift construction in [JOINT.md](JOINT.md) exhibits this loss of information. For a binary shift in one measurement the receipt is a fair bit, the answer is a fair bit and the posterior vector has law one half at each point mass. Inverting the unseen orientation still costs error $1/2$.
* Common optimal fixed experiments are also insufficient. A fixed word can have the same optimal decoder and Bayes value in every history, while the best second action after a receipt depends on the old history.
* Our stronger **fixed score summary** will require equal risk for **every** terminal decoder for each word, as well as equality of the joint visible marginals. This can still lose something. We characterize exactly when it cannot.

**A routing example with genuine zero-one reporting.** Take $h\in\mathbb Z/m$, $m\ge2$. The first forced action reveals $R$, uniform on this group. Choose $a$ next. The second observation is $C=B$ for an independent fair bit $B$, except when $a-R=h$, in which case it is fresh fair noise. A late fair bit $q$ requests $B\oplus q$. For each fixed $a$ the joint visible law, the target marginal, and the unlabelled distribution of posteriors agree in every history. The decoder $C\oplus q$ attains the individual optimum $1/(2m)$ in all histories. Every proper subset can achieve zero with feedback by choosing $a=R+j$ for a missing $j$. The whole family has optimal common error $1/(2m)$. Indeed under uniform hidden $h$ any action fails with probability $1/m$, and on that event $B$ remains fair. A fixed action attains the bound. For $m=2$ this needs only two measurement dates and two possible first receipts and second actions. Without a contingent action opportunity, common fixed optima for all words and their common values already give a common optimum. For $m=3$ every pair works and the triple fails. In this example suboptimal decoders may differ in risk across histories.

## 2. The missing component of a loss table

For each late question $q$ fix a default report $d_0$. Denote the columns on $Y$ by $\ell_{qd}$, put $b_q=\ell_{qd_0}$ and $c_{qd}=\ell_{qd}-b_q$. Define the number

$$
\omega_q=\max_{\mu,\nu\in\Delta(Y)}
\left\{\langle b_q,\mu-\nu\rangle:
   \langle c_{qd},\mu-\nu\rangle=0\ \text{for every }d\right\},
\qquad \Omega=\max_q\omega_q .
\tag{10}
$$

This is a finite linear program on two probability vectors per question. It measures the largest shift in expected loss invisible to all report comparisons. Reversing the two vectors makes the absolute-value version equivalent. It is independent of the default choice. It lies in $[0,1]$. For signed $x$ of total mass zero annihilating all contrasts,

$$
|\langle b_q,x\rangle|\le\omega_q\sum_y(x_y)_+.
\tag{11}
$$

For $x\ne0$, its positive and negative parts have equal mass. Normalize them to probabilities and apply (10). This proves (11). If $\omega_q>0$, attaining laws in (10) have TV one and disjoint supports. Otherwise (11) improves the maximum strictly.

There is an equivalent loss-only formula,

$$
\omega_q=\min_{\sum_d\alpha_d=1}
  \operatorname{osc}_{y}\sum_d\alpha_d\ell(q,y,d),
\qquad \operatorname{osc} f=\max f-\min f .
\tag{12}
$$

The coefficients may be signed. They are a proof certificate, not an implementable random action. To see (12), any affine combination has the same integral difference as $b_q$ on the pairs in (10). This gives one inequality. For the reverse, take the compact convex set of all pairs
$( (\langle c_{qd},\mu-\nu\rangle)_d,\langle b_q,\mu-\nu\rangle)$
for arbitrary $\mu,\nu$. For $s>\omega_q$ the point $(0,s)$ is outside it. With the closest point argument of [Theorem 1](MODEL.md), there are coefficients $(a,t)$ whose scalar product is strictly smaller everywhere on the set than $ts$. The origin belongs to the set so $t>0$. Divide by $t$. Maximizing over arbitrary pairs now shows that $b_q+\sum_d(a_d/t)c_{qd}$ has oscillation below $s$. The infimum is attained by subtracting the value at one fixed $y$ from every candidate column. The resulting affine subspace is closed in finite dimension, and a uniform oscillation bound makes it bounded on the corresponding sublevel set.

**Theorem 5.** For a fixed loss table the following are equivalent.

1. In every finite controlled experiment, if all histories have the same fixed score summary, every common adaptive policy has equal risks across histories.
2. For every $q$ the column $b_q$ lies in $\operatorname{span}(\mathbf1,\{c_{qd}\}_d)$.
3. $\Omega=0$.

The equivalence still holds if equality of each $(Q,Y)$ marginal is added to the summary. The necessity already follows from two histories and one binary feedback opportunity.

**Proof of sufficiency.** For histories $i,j$ and a fixed $w$, set $x_{u,q}(y)=P_i^w(u,q,y)-P_j^w(u,q,y)$. Each vector has zero mass by visible marginal equality. Every terminal decoder $d(u,q)$ has zero difference of total risk. Compare the default decoder with the decoder that changes just one cell $(u,q)$. This shows $\langle c_{qd},x_{u,q}\rangle=0$ for every $d$. Thus the residual at this cell is independent of its decision and equals $\langle b_q,x_{u,q}\rangle$. Condition 2 or 3 kills it pointwise. Equation (1) proves 1. Conditions 2 and 3 are equivalent by (12), or directly by taking the annihilator of the constant and contrast columns and using (11). The converse to 1 is the construction below.

A zero-one loss with the complete finite report alphabet has zero defect. Its uniformly averaged column is constant. With two truths and at least one nonconstant contrast, constants and that contrast already span the whole space. A nontrivial failure therefore needs at least three truths in that setting. Normalized square loss on $Y=D=\{-1,0,1\}$ is a minimal such example. Take $\ell(y,d)=(y-d)^2/4$. The contrasts see only the mean. A point mass at zero and a fair sign agree on every contrast but differ in default risk by $1/4$, and $0\le y^2/4\le1/4$ proves $\omega=1/4$. For a signed-only neutralizer take rows $(0,1/4)$ and $(1/2,1)$. The affine weights $(3,-2)$ equalize the loss at $-1/2$, while no probability mixture does.

## 3. Quantitative result for an arbitrary number of histories

Assume the fixed score summary agrees, and the joint TVs satisfy budgets $\delta_w$ as in [JOINT.md](JOINT.md). From (11) and the decoder isolation above, the signed residual for each fixed $w$ has absolute sum at most $\Omega\delta_w$ over the visible atoms. Its total is zero by the equality of fixed absolute risks. On any subset, the absolute value of its sum is therefore at most $\Omega\delta_w/2$. Also on each atom it is bounded by $\Omega$ times the common visible mass. Applying Lemma 2 to a realized route and using normalization gives

$$
|R_i(\pi)-R_j(\pi)|\le \Omega\,\Gamma(\delta/2)=:g_{\rm weak}.
\tag{13}
$$

The factor $1/2$ uses equality of *absolute* fixed risks, even though the local contrast argument alone does not. Apply the common lottery of Theorem 3 with $g_{\rm weak}$ in place of $g$. This bounds the regret of a cell of size $k$ by $g_{\rm weak}(1-1/k)$. With no TV information insert $\delta_w=1$.

**Sharp family and necessity in Theorem 5.** Choose a question attaining $\Omega>0$ and laws $\nu_L,\nu_H$ from (10) giving the lower and higher risk. Every report has exactly the same excess $\Omega$ between these two laws. Let $h\in\mathbb Z/n$, $n\ge2$. The first forced measurement gives uniform $R\in\mathbb Z/n$. After seeing it choose $a\in\mathbb Z/n$. The final receipt is constant. Conditional on $a-R=h$ draw truth from $\tau\nu_L+(1-\tau)\nu_H$, otherwise from $\nu_H$, with $0\le\tau\le1$. Reveal the chosen question after the action. These conditional draws define ordinary controlled kernel rows. Conditional target generation is allowed in this theorem.

For each fixed $a$ every history has the same visible marginal, the same target marginal and the same unlabelled posterior distribution. For **any** decoder reacting to $R$, exactly one branch has its expected loss reduced by $\tau\Omega$, regardless of what is reported there. All fixed scores agree. Every pair of distinct histories has fixed-word joint TV $2\tau/n$, by disjoint supports. With feedback the informed optimum always obtains the reduction. In a cell of size $k$, a uniform hidden offset allows any common policy to select the reduced branch with probability only $1/k$. A uniform guess and a common optimal report achieve that for each history. The cell regret is exactly $\tau\Omega(1-1/k)$. For uniform budgets take $\tau=\min(1,n\delta/2)$, giving equality in the bound obtained from (13) for these menus. Equations (8) and (9) consequently use this same sharp factor on this family. In particular $n=2,\tau=1$ proves necessity. The squared example has common regret $1/8$ even after checking all 18 combinations of fixed action and terminal decoder.

There are two distinct routing obstructions. Reversing the rule, with a **single expensive** branch per history and $\tau=1$, lets every proper subset share a zero-regret policy. The full set has regret $\Omega/n$. The same all-decoder and marginal equalities persist. At $n=3$ the squared example gives a pairwise-compatible triple with full gap $1/12$.

## 4. Exact two-history value for a fixed receipt law

Fix the action and observation alphabets and **all** physical receipt marginals $\rho_w(u)$ for fixed words. They must be causal as described in [MODEL.md](MODEL.md). Allow arbitrary conditional terminal laws including a constant late question. Require equality of the full fixed score summary between the two histories and joint TV allowances $\delta_w$. The question law may be chosen as part of the worst-case experiment. It is not silently varied in a claim about a given task generator.

For two pure nonanticipating action selectors $f,g$ let
$E_f(w)=\{u:f(u)=w\}$. Put

$$
A_w=\rho_w(E_f(w)\setminus E_g(w)),\qquad
B_w=\rho_w(E_g(w)\setminus E_f(w)),\qquad
\phi_w(x)=\min\{\delta_w/2,x,1-x\}.
$$

**Theorem 6.** Over this class of plants the largest optimal common worst informed regret, allowing perfect recall and private coins after the cut, equals

$$
\boxed{\frac{\Omega}{4}\,
\max_{f,g}\sum_w\bigl[\phi_w(A_w)+\phi_w(B_w)\bigr].}
\tag{14}
$$

The maximum in (14) can be computed by linear constraints and binary flow variables on **two copies** of the history tree. A separate recursion and exact tests appear below. The formula also holds if the target and question marginals are required to agree across the pair for each word.

**Upper bound.** The case $\Omega=0$ follows from Theorem 5. Otherwise divide the cell residuals in Section 3 by $\Omega$, summing over questions to get numbers $z_w(u)$. They satisfy

$$
\sum_u z_w(u)=0,\qquad |z_w(u)|\le\rho_w(u),
\qquad \sum_u|z_w(u)|\le\delta_w.
\tag{15}
$$

These exact identities explain the three caps in $\phi$. Each subset sum is bounded by its mass, by its complement's mass, and by half the allowed absolute sum. Every deterministic plan with action selector $f$ has risk difference $\Omega S(f)$, where $S(f)=\sum_u z_{f(u)}(u)$. Thus $S(f)-S(g)$ is at most the sum in (14) since shared events cancel.

Let $\pi_0,\pi_1$ be the two informed optima. Write $x=R_0(\pi_1)-v_0$ and $y=R_1(\pi_0)-v_1$. Both are nonnegative and $x+y$ is the difference of their two risk differences. Randomly choosing $\pi_0$ with probability $x/(x+y)$ and $\pi_1$ otherwise gives worst regret $xy/(x+y)\le(x+y)/4$. If $x+y=0$ either plan works. This proves the upper bound.

**Sharpness of (15) for two routes.** Fix a maximizing pair of selectors. For each word split the tapes into the two exclusive sets and the remainder. Write their masses as $A,B,1-A-B$. Assign signed totals

$$
x=\phi_w(A),\qquad y=-\phi_w(B),\qquad z=\phi_w(B)-\phi_w(A).
$$

The first two fit. The last fits because $\phi_w$ is symmetric about $1/2$ and 1-Lipschitz, so $|\phi_w(B)-\phi_w(A)|\le|1-B-A|$. Their absolute sum is $2\max(\phi_w(A),\phi_w(B))\le\delta_w$. Spread each total proportionally to $\rho_w$ on its own group, assigning zero on empty groups. This constructs an array satisfying (15), independently for every word, with $S(f)-S(g)$ equal to the maximum. No other two selectors can have larger spread by the upper argument.

**Realization as a plant.** Use the stipulated common receipt generator and keep the action and receipt prefix in the hidden state. At the end reveal a fixed maximizing question. Given $(w,u)$ with $\rho_w(u)>0$ put $r=z_w(u)/\rho_w(u)$. Under history 0 choose the high law $\nu_H$ with probability $(1+r)/2$ and the low law otherwise. Under history 1 interchange the weights. Zero-mass cases are arbitrary. This produces joint TV exactly $\sum_u|z_w(u)|$, common target marginal $(\nu_H+\nu_L)/2$ per word, and equal fixed risk for every decoder by the zero sum. Every report costs $\Omega$ more under $\nu_H$ than under $\nu_L$, so a common constant report minimizing the midpoint law is optimal on all branches. With this report the two risks are $c\pm\Omega S(f)/2$, where $c$ is that minimum midpoint risk. Other reports can only increase the corresponding midpoint term. If $l=\min S$ and $v=\max S$, the informed optima are $c+\Omega l/2$ and $c-\Omega v/2$. Any common randomized policy has average regret at least $\Omega(v-l)/4$. Mixing the two extreme selectors equally attains it in both histories. This proves (14).

**Computation without listing algorithms.** Take two copies of the binary realization flows from Section 3 of [MODEL.md](MODEL.md) through the action dates. At complete word and tape let $x,x'$ be their two 0/1 realization indicators. Use $0\le z\le x$, $z\le1-x'$, $z\ge x-x'$ for the first exclusive indicator, and swap roles for the other. Compute $A_w,B_w$ by multiplying by $\rho_w(u)$ and summing. A nonnegative auxiliary $v$ for each $\phi_w(t)$ is bounded above by $\delta_w/2,t,1-t$. Maximize their sum. This is an exact mixed integer linear program of size polynomial in the explicit trace tree.

The executable `paired_value` instead propagates sets of two vectors of exclusive masses. A node tracks the common receipt prefix and both action prefixes. For each possible action pair take the Minkowski sum of the successor sets over the next receipt. Unite these sets over action pairs and discard duplicates. At a leaf return zero for identical words or put the corresponding $\rho$ masses on their two exclusive word coordinates. These are exactly the attainable profiles by induction, since subtrees at distinct receipt prefixes can be chosen independently. The number of distinct profiles can be large. The independent oracle also enumerates pairs of tiny selectors and solves (15) by rational vertex intersections or by feasible signed mass moves.

For two possible actions after one forced binary receipt with probabilities $p,1-p$ independent of the later action, and both TV allowances 1, (14) gives $\Omega\min(p,1-p)$. Choose opposite actions on each symbol and swap them in the other selector. Every nonconstant exclusive set has that same cap. For the square loss the answer drops from $1/8$ at $p=1/2$ to $1/40$ at $p=1/10$, despite identical alphabets and allowances. At one available action the exact answer is always zero.

## 5. The boundary for immutable targets

A purely evidential experiment often has an extra physical restriction. The question and truth may already be drawn jointly before any sensing, kept hidden, and the question shown only at the end. Measurements can be correlated with them, but no policy changes their law. It is important to impose this for the *actual controlled process*. Equality of their marginals across all fixed words does not imply invariance under feedback.

**Theorem 7.** For a fixed pair of histories suppose every fixed experiment has equal risk under every terminal decoder. No visible marginal equality is needed for this statement. Then for each feedback selector $f$ **all** its terminal decoders have the same between-history risk difference as a single default report $d_0(q)$. In particular all adaptive risks agree iff the default risk agrees under every selector.

Indeed compare two fixed-word decoders differing at just one $(u,q)$. Subtraction of the two equalities removes every other atom. Thus at $(u,q)$ the risk difference from the two models is independent of the report. Apply this at the selected word $f(u)$ then sum. This is `default_identity`. The remaining test only compares expected default losses under physical controls. It can be run by (2) with a single forced report and signed initial prices $(1,-1)$ and $(-1,1)$. The scalar minimum recursion is algebraic even at signed prices. The two minima are both zero exactly when the default difference vanishes on every tree, because a fixed word already gives zero.

The formal statements `controlled_default`, `fixed_feedback_iff` and `immutable_shared_optimum` in [Sharing.lean](Sharing.lean) work directly with the physical kernels. The last uses invariance of the $(Q,Y)$ law on every routed sensing tree relative to one fixed word. This is the exact implication from a pre-existing target needed in this argument.

When $(Q,Y)$ is policy-invariant separately in each history, any default depending only on $Q$ has the same expected loss as on a fixed word. That word's equality then proves sufficiency, **even for positive loss defect**. The controlled counterexamples of Sections 3 and 4 deliberately lack this invariance. The zero-one example of Section 1 has an immutable truth but preserves only the optimal scores and decoder, not the scores of every decoder.

**A controlled check with a pre-existing target.** Draw $Y=0$ with probability $1/2$ and $Y=\pm1$ each with probability $1/4$, and independently draw a fair $R$. Reveal $R$, take a binary action $a$, then return $C=\mathbf1_{Y\ne0}\oplus h\oplus a\oplus R$. Use normalized square loss. The fixed-word joint TV is 1 between the two histories. Nevertheless $(R,C)$ is uniform under either history even with feedback. Conditional target means are zero. Every report table has risk $1/8+\mathbb E[d^2]/4$ in both models. The oracle checks 324 combinations of selectors and report tables. The absolute risk $1/8$ is irreducible here and the memory penalty is zero, unlike the action-dependent square-loss example.

There is also a sharp approximate result for this interface. Assume a common default $d_0(q)$ has equal expected losses across the two histories under every sensing selector, as happens when the two policy-invariant $(Q,Y)$ laws agree. Suppose

$$
|R_i(w,d)-R_j(w,d)|\le\eta_w
\quad\text{for every report table }d(u,q).
\tag{16}
$$

Then replace $\delta$ by $\eta$ in Theorem 3, including its cell and old-tag bounds when (16) and the default condition hold across the cell. To see this, for each played word use the proposed decoder on the tapes routing to that word, and the default on its complement. This is a valid fixed-word decoder. Its risk difference equals the change from default restricted to those tapes since the full default difference on the fixed word is zero. Sum the differences over played words. The default cancels under feedback as well, leaving exactly the desired adaptive risk difference. Lemma 2 and the loss range finish the bound.

Condition (16) is decidable without decoder enumeration. For each sign and word sum over $(u,q)$ the maximum over $d$ of the signed unnormalized expected-loss difference at that atom. The larger of the two sums is the least $\eta_w$. It never exceeds joint TV and can vanish for arbitrary changes to irrelevant coordinates. The shift construction of Theorem 3 has a common pre-existing truth. Reporting the inverse shift for one of two distinct offsets on a fixed word witnesses the entire fixed TV difference, so the bound for (16) is sharp even within that immutable class.

**Scope.** The worst-case lower construction may change the conditional target law after the chosen action. It need not model a pre-existing immutable truth. The upper bounds always apply to that smaller class, and the shift plant of [JOINT.md](JOINT.md) does use an immutable truth. For a fixed physical plant rather than a worst-case class use Theorem 1.
