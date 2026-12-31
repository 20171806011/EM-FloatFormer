# Independent referee report, pass 1: split, decision transfer and protected edits

**Verdict.** The displayed identities and sharp frontiers in the three drafts survive under their intended hypotheses. I found **two materially unsafe readings** of the surrounding text, one on the reference law after a history (DR2) and one on pooling contexts (ED3), with exact counterexamples below. Tighten those points before publication. The fixed-price/all-prices distinction in DR4 is correct; an ambiguity-robust policy must also share its reports, not merely its address tree. DR5 is genuinely multiclass; DR6 as written is binary and permits both decisions at a tie. None of the finite checks below proves a continuum or a large-block limit.

## Boundary and replay

The line numbers below refer to these source versions, identified by SHA-256 prefixes. I did not edit any of them.

| Reviewed file | SHA-256 prefix |
|---|---|
| stages/M1_master.md | 8C72B52BE571A2DB |
| stages/M1a_transfer.md | 4002A3A4D5C630A6 |
| stages/M2a_edits.md | 75F4D17629D4805F |
| repro/umt_exact.py | D0716C3BEE0AAC68 |
| repro/check_master.py | 392EF65E51BE24DE |
| repro/check_transfer.py | EE78BA2EECDBCF3E |
| repro/check_edits.py | 8FC58F2CEDD96D62 |

I inspected the three author checks and their interval helper, and ran each successfully under Python 3.12.7 with assertions enabled. For the residual KL issue I also checked the recursion in BK3; this is not a separate audit of BK. My independent script is **repro/check_audit_dr.py**, with no author-code imports. All four commands, from the workspace root:

~~~text
python -B -X utf8 repro/check_master.py
python -B -X utf8 repro/check_transfer.py
python -B -X utf8 repro/check_edits.py
python -B -X utf8 repro/check_audit_dr.py
~~~

The author checks passed M2–M5, including A72 4/16/4; DR1–DR6, including 218 binary laws; and ED0–ED3. My check passed 40 crossing-cap cases (14 with actual clipping), 7 noncrossing cases, 6,561 ordered menu pairs, 389 multiclass entropy-grid tests, 638 refinement/mean tests, and DR6 samples with 49 accepted and 48 rejected candidates among the structurally admissible cases processed. It also tests conditional reweighting, product covers, causal tables, law ambiguity, nonlinear amplification, nonunique ellipsoid contacts and robust versus retuned edits. Entropy comparisons reduce rational linear combinations of logs to **integer product comparisons** by clearing denominators. This independently tests signs and equalities rather than treating overlap of two outward intervals as equality. The author helper's positive atanh tail, powers-of-two reduction and interval operations are suitable for its current uses. Every checked script guards against disabled assertions.

## Corrections and adversarial examples

### 1. DR2, line 65: restart the product law and count remaining KL only once

The proof of the decision bound requires **the same starting prior**. At a positive actual history $h$, restart the product comparison with $q=P(T\mid h)$ and unread reference rows $\prod_{i\in U}W_i^t$. This is not necessarily $Q(\,\cdot\,\mid h)$, which uses $q^0=Q(T\mid h)$. With this restart, the replacement for $\delta$ is $R(h)$ of BK3. Without it, the text about replacing $\delta$ by unread KL is false in general.

For example let $T,U$ be independent fair bits, $V=U\oplus T\oplus E$ with independent $E\sim{\rm Ber}(1/8)$, and let the fresh column be $Y=T\oplus N$, with independent $N\sim{\rm Ber}(1/4)$. All single-column supports are common. At $U=V=0$ the true prior of $T=1$ is $1/8$ whereas the original product prior remains $1/2$. The unread conditional row KL is exactly zero. The true one-read decision gain is zero (even the larger posterior is only $3/10$); the original product gain is $1/4$. Restarting at $1/8$ fixes the comparison.

Likewise, a visit-weighted sum of **remaining** KLs is bounded at an interruption, or across a disjoint antichain, not across every nested node. Prepend an independent fair column to the example: the root and the first frontier each retain $\ln2-h(1/8)$, so charging both doubles the budget. The all-depth additive charges are $a_i(h)$, not $R(h)$. Suggested replacement: “Restart the unread reference rows at the true node posterior. At an interruption the average remaining KL plus the expected sum of already incurred one-step discrepancies equals the original budget used (BK3).”

### 2. ED3, lines 83–92: the information frontier must be applied conditionally

The identity $\mathfrak r_Z-\mathfrak r_W=2\rho\sigma(D_W-D_Z)$ is correct. The sentence transferring DR3 sharply should explicitly condition on $W=w$. Take a resolved initial group of mass $1/2$ and a fair group of mass $1/2$. Refine only the fair group by a binary symmetric channel of error $2/5$. Then
$$
D_W=1/4,\qquad D_Z=1/5,\qquad I(S;Z\mid W)=(\ln2-h(2/5))/2.
$$
The independent integer check gives $h(1/4)-I(S;Z\mid W)>h(1/5)$. Consequently substituting the pooled $D_W$ for the prior error in the *upper* gain bound of DR3 yields a strict contradiction. Pooling may conceal how close the individual contexts are to a decision boundary.

**Exact fix.** Write $e_w=\min_s P(S=s\mid w)$, $s_w=I(S;Z\mid W=w)$, and $d_\pm(e,s)$ for the two DR3 gain bounds. Use $2\rho\sigma\sum_w P(w)d_\pm(e_w,s_w)$, which is sharp when one can choose each conditional experiment freely. With only total $I$ known and fixed context law, minimize the lower sum or maximize the upper sum over $0\le s_w\le h(e_w)$ and $\sum_wP(w)s_w=I$. Compactness gives extrema and independent conditional DR3 constructions attain them. A restricted panel may exclude those constructions. With one initial node no correction to the formula is needed.

### 3. DR4, lines 110–137: retain the quantifier order through the report

The two cone inclusions are exactly right for **all** nonnegative price vectors and the indicated conversion $\lambda$. At one price they are unnecessary. In bit-equivalent information units choose $\lambda=1/\ln2$, a fair binary source and one BSC of error $1/4$. Payoffs are $1-h(1/4)/\ln2$ and $1/4$. The decisions agree at prices $1/8$ and $1/4$ in these units, but at $1/5$ information stops and risk continues. Conversely the equiprobable posteriors $1/8,3/8$ have mean $1/4$, no decision gain, yet more than $1/20$ bit of information. At price zero the risk continuation ties; at $1/20$ it strictly loses. This also checks why a weak tie at one price does not repair all-price implication.

For unknown laws, the stated pointwise continuation test is not a robust delivery rule. Make “common witness” explicit: if the law stays unknown it includes the **terminal decision kernels**, unless later disclosure is declared. For $T,U$ independent fair bits and $V=U\oplus T\oplus\theta$ with unknown world $\theta=0,1$, both marginal tables are the same. Reading both coordinates is the same tree and is perfectly informative in either known world. For any common answer rule the two errors sum to one, even with private randomization, because the transcript laws coincide and the correct answers are complementary. Thus at any strictly positive total price below $1/2$ both optimized in-world gains are positive but no common continuation has positive worst-world decision gain. The existing warning is sound; spell out the word “reports” to preclude taking a max over address trees alone.

## Proof coverage and secondary precision edits

**M1–M2.** The experiment split is exact for a pre-question encoder using only the supported row and declared coins. Conditional question probabilities must reweight the label posterior; the independent example changes $2/3$ to $6/7$. Recombination, disjoint support, stabilizer transport and joint-law covariance are valid. Conditional enforcement on each public tape is stronger than equivariance merely after averaging an unobserved seed; preserve M1's distinction when stating M2. KL data processing, Pinsker and the finite hull/separation arguments suffice in their stated setting.

**M3.** A minimal infeasible set has a single witnessing question; deleting each row supplies the points used in the affine-dependence proof. The refusal column in the $k$-row example really is constant. Every full-product cell projects into feasible sides by fixing the other questions. Fractional primal and dual tensorize, the harmonic charges are per box, and first-side counting gives the stronger recursion. Exhaustion of the triple-conflict cube rules out every four-box cover and finds a five-box cover. This does not assert analogous tensorization for a globally coupled edit.

**M4–M5.** The projected polytope has finitely many implementing tables independent of blocklength. Rounding down and restoring zero-cost reproductions does not increase distortion, including at $D=0$. In the type modal-count sentence, restrict to positive-probability symbols first; a count vector outside that support already has zero mass. The causal construction uses the current *table*, not the realized question, as a function of $(M,X^{i-1})$. Greedy adverse questions need not maximize total cost; they only have to produce one allowed word, which suffices. Block regularization for joint decoding avoids a false single-letter inference. The A72 costs and the $11/64$ worst case of the four-label mean witness check out; the label proof does not establish optimal fixed-count risk.

**DR1–DR2.** For an extremum the mean coordinates already include normalization, leaving at most $m+1$ positive atoms with the information moment. Separation from an exterior point avoids assuming an endpoint dual optimizer. The zero-regret polytope, margin estimates and rare off-prior atom proof of $\Gamma$ work. Qualify “tied actions” at line 56 as **distinct Bayes-optimal** columns on the **full simplex**, not merely any tied competitors or any lower-dimensional domain. For example, on $P=\{(t,t,1-2t)\}$ with loss columns $(1,0,0)$ and $(0,1,0)$, they tie everywhere but $\Gamma=0$. The panel hull must be taken separately in each world. The entropy continuity inequality uses the actual TV, or a maximization over its admissible interval, as stated.

**DR3.** The entropy chord and Jensen constructions preserve the prior at the lower and upper ends, including $p=1/2$ and zero information. At crossing caps $r_++r_-\le1$ is sufficient, since the endpoint law also suffices to realize the proposed gain. Entropy perspectives establish clipping, including the zero-mass branches; $p=1/2,t=0$ is the constant posterior. At $u\le1/2$ add the feasible entropy range for completeness: $[L_{l,u}(p),h(p)]$ for $l<u$, and the singleton $\{h(p)\}$ for a degenerate cap. This follows by the same chord and Jensen argument. The substitution gap and zero at $\ln(5/4)$ check out; the comparison is of the experiments' **post-observation** errors, not of optional optimal policies that might skip both at a high price.

**DR4.** A bounded resource vector bounds the sum of conic coefficients because every continuation charges at least one count. Thus closure and the positive payoff multiplier in separation are justified. Price orthant perturbation for weak ties needs strictly positive total count, as assumed. I cross-checked the primal packing and price-vertex extrema independently in two dimensions, including fractional visit vectors and redundant actions. These are geometric menus, not a claim that all synthetic payoffs come from one panel. The affine characterization for unrestricted singleton menus follows by balancing the same barycenter against a common compensating atom in the relative interior. A nontrivial finite table cannot be affine minus strictly convex KL along a nonzero subsegment.

**DR5.** No counterexample found for any $m\ge2$ under the specified optimization over initial experiments. The crucial inequality is $w/a\le w+(1-a)c$ for positive coverage, not $w/a\le w$. Filling under a coordinate cap minimizes entropy, and between adjacent reciprocal-cap changes its entropy is concave, so convexifying the finite point list is valid. Conditional Jensen plus the two group constraints gives exactly the stated piecewise $\mathcal F$, including $F=0$. Aligned tail permutations have mean $b(u)$; full permutations have uniform mean. Their interpolation reaches $b(x_0)$ precisely in the needed range $u\le x_0$. On the plateau with $F>0$ the answered group contributes an interval $[0,A]$ and the refused group $(0,B]$ with $B>0$, giving every strictly positive total up to $A+B$. One must keep the initial refusal strict; $s=0$ is a separate case. If $F=0=x_0$ there is no positive feasible $s$. The fixed fair/refused binary subfamily has a different small-information frontier; both its branches and the strict no-tie numerical example are consistent. The independent check uses $m=2,\dots,9$, both breakpoint and off-breakpoint prices, and cyclic permutations in place of factorial enumeration.

**DR6.** Here $0<c<1/2$ and both tie decisions are available. For fixed feasible $w$, varying the refused mean keeps the entropy interval connected: the two continuous endpoints are ordered over a connected interval. The lower endpoint over means uses $r=c$; the upper endpoint is nondecreasing in $w$ by the ordered derivatives of binary entropy. Thus testing the largest candidate really excludes all smaller $w$ when it fails. Zero and full coverage and $E e=1/2$ cause no division problem with the stated omissions. Do not transfer the closed test to mandatory answering at a tie: $p=c$, $s=0$, $a=w=0$ is feasible with a tie refusal but impossible with that mandate.

**Optional fixed-prior multiclass extension, not needed to validate DR6.** With free tie choices, label each posterior by its decision cell $A_i=\{x:x_i\ge1-c,\ x_i\ge x_j\ \forall j\}$ or $A_\bot=\{x:\max_jx_j\le1-c\}$ inside the simplex. For a fixed prior $p$ and proposed coverage and wrong mass $a,w$, use nonnegative masses $t_i$ and vectors $y_i\in t_i A_i$ with $\sum_i y_i=p$, $\sum_{i\ne\bot}t_i=a$, $\sum_{i\ne\bot}(t_i-y_{i,i})=w$. If infeasible, reject. Otherwise the maximum conditional entropy is the maximum of $\sum_{i:t_i>0}t_i H(y_i/t_i)$ under these constraints, by collapsing each cell to its mean. The minimum is the linear program over weighted vertices of the labeled cells with the same moments, by splitting each posterior into vertices and concavity. Closed cells and compactness give attainment; mixing the two laws preserves all moments, and DR1 implements them. Thus the interval test generalizes, but the binary one-variable formula need not. Open tie faces require extra care.

**ED0–ED1.** The independent sign archive already determines each requested correction direction and the unchanged protected output, so positive universal slack fails. If the optional extra label split is retained for a deterministic archive, specify an invariant independent bit in the archive-time signal, not a public tape whose per-tape label count stays unchanged. The nullspace rank criterion, ball radius and minimum norm follow from the orthogonal decomposition. The nonlinear converse uses a convergent scaled subsequence; the forward construction needs the actual protected chart. The amplification is an infimum, not necessarily a uniform bound attained at finite radius: take $u_1+u_2=u_1^2$ and $T=3u_1+2u_2$. On $u=(t,-t+t^2)$ the ratio of squared norm to squared output tends to $2$ but exceeds $2$ for all sufficiently small negative $t$.

**ED2.** The pointwise perturbations for possibility and robust delivery are allowed to depend on the tested input; the retuning adversary must be one function for **all** inputs. The draft respects that distinction. The projected fixed-point bound is valid for singular $J$. In the sphere exchange, interior contacts may be nonunique, but the common trust-region multiplier implies the same active slope. At the origin use a minimal singular direction for zero request; the $\epsilon I$ augmentation passes only between the two scalar objectives, not between model classes of different dimension. State $\tau\ge0$ in the radius corollary and take differentiability on a neighborhood of the ball, or keep $\rho=0$ as a trivial separate case.

An independent exact nonunique-contact witness is $J=\operatorname{diag}(9/5,1)$, $b=(56/75,0)$, $\rho=2$, $\eta=32/39$, $L=1/3$. At $r=1$ use $z=(5/13,\pm12/13)$, $w=(3/5,\pm4/5)$, $\delta=13/15$. Then $Jw-b=\delta z$, $J^\top z=(15/13)w$, $g'(1)=15/13$. On the unit normal circle,
$$
\|J^\top z\|^2-(\delta+b_1z_1)^2=
((9/5)^2-1-b_1^2)(z_1-5/13)^2,
$$
so $d(1)=-\delta$. The single adverse model of ED2 has projected residual $47/390+(L/2)\|u-w\|^2$ and attains equality at $w$. Thus $v_-=0<v_*=47/390<v_+=g(56/135)$. For the last equality, below radius $56/135$ use $\|Ju-b\|\ge b_1-(9/5)\|u\|$ and slope $g'<9/5$; above it use monotonicity of $g$. This exercises all three quantifiers rather than just the one-dimensional radius example.

**ED3.** The support proof remains valid for zero tolerance without a strict interior point. For frozen independent leaf blocks the protected ellipsoid scales by $E|m_Z|$; for a protected conditional mean the median dual instead follows by centering and selecting a fractional sign on ties. The lower-coefficient example approaches equality, and Pinsker with $|m_Z-m_W|=2\,{\rm TV}$ gives the information upper bound. The pooling restriction in correction 2 is essential.

## Remaining risk

The checks do not establish attainability in a fixed physical panel, identify an unknown world, certify nonlinear derivative bounds from samples, or permit shared-budget editors to act independently across labels. Preserve these scope limits in the combined theorem. No unfinished external result is needed for the parts audited here.
