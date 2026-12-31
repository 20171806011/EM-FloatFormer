# Pass 2 decision review: what a stopped experiment actually buys

**Verdict.** I found no blocking counterexample to M1–M5a, DR1–DR6, BK1–BK9 or ED3 in the revised versions identified below. This is an internal adversarial review of the mathematics and finite certificates, not an external review or a statement about empirical models. I first examined the stage proofs and author certificates without consulting the audit reports. I then read the two relevant pass-1 reports and revisited the changes. Several statements are false under superficially similar quantifiers; the version below distinguishes them. I derived and communicated the refinements now recorded as M5a, DR1a, DR4a, BK5b–c and BK8e. A further optional **uniform diameter / prior-floor / dependence transition** with a matching lower bound is proved at the end of this report.

## Review boundary and replay

SHA-256 prefixes identify bytes, not merely filenames. I changed none of the following manuscript or author files.

| Path | Initially reviewed | Reviewed after in-session revisions |
|---|---|---|
| stages/M1_master.md | F1E9B1149E0E5FCBAF75 | 923999FC3BCBAEDB0ABB |
| stages/M1a_transfer.md | 62DD8A165A20654725C1 | 83B6ED36EF22388A602C |
| stages/M1b_bellman.md | 21297B4A184AE3B5A5CA | CFBD22A0779E70264196 |
| stages/M2a_edits.md (ED3 and interface checks) | 53593F14E2911BEA9F57 | 09A0D046BC22F30BAB9D |
| repro/check_master.py | 392EF65E51BE24DE8D50 | BDE4CDE406E0AA904BF3 |
| repro/check_transfer.py | EE78BA2EECDBCF3ECED8 | same |
| repro/check_bellman.py | 07DD63267331228C90FD | same |
| repro/check_edits.py | FF3A35FA65F1BFDB9143 | same |
| repro/umt_exact.py | D0716C3BEE0AAC686B9E | same |

The later checks of the earlier reviews used stages/AUDIT_pass1_DR.md (75CDE594C1A624DAA391) and stages/AUDIT_pass1_BK.md (EC696F9687BD4C3D17B1). Python 3.12.7, workspace root, no third-party packages, no bytecode output. Each command passed.

~~~text
python -B -X utf8 repro/check_master.py
python -B -X utf8 repro/check_transfer.py
python -B -X utf8 repro/check_edits.py
python -B -X utf8 repro/check_bellman.py
python -B -X utf8 repro/check_audit_dr.py
python -B -X utf8 repro/check_audit_bk.py
python -B -X utf8 repro/check_review_decision.py
~~~

My independent script (31EAE18880C0B332AD96) imports only the standard library and rejects disabled assertions. It checks the four-label optimum, the output-count lower bound, transfer cones with a harmful optimizer, clipped entropy, refusal and editing laws, nontrivial marginal tilts and private mixtures, hidden activation, paid replay, 20 selector profiles plus 24 profiles with three independently varied budgets, weighted two-world Bellman games, and all 297 world-labelled B73 nonterminal cylinders at both endpoint prices. The proof below does not rely on an external archive tail or information conjecture.

**Interval method.** Scaling by powers of two and, when needed, taking the reciprocal of the scaled argument times two reduces logarithms to $\ln(1+t)$ for $0\le t\le1/2$. Use $\ln2=\ln(3/2)+\ln(4/3)$. The alternating partial sums through orders 84 and 85 enclose the integral of $1/(1+t)$, directly by the geometric-series remainder. With each magnitude floored on the $10^{-25}$ grid, the even partial sum has 42 positive and 42 negative terms. Subtract 42 grid units from its signed floor sum for the lower bound; add 43 and the next floored magnitude for the upper bound. Rational linear operations propagate both endpoints. Strict comparisons have disjoint enclosures. Interval agreement is not an equality proof. The author helper's positive atanh remainder and the independent scaled sums in check_bellman.py use different enclosures; I checked their tail powers, sign handling, zero support, grid rounding and uses of interval maxima.

## Changes tested against failure cases

1. **Seeds.** The fixed-row, swapped-label example defeats a pathwise interpretation of kernel covariance. M2 now explicitly requires a deterministic equivariant map per fixed seed for the stronger guarantee. ED0 now identifies the extra split coin as an observed invariant input, not a public tape. Correct.
2. **Conditioning and antichains.** Restarting the product at the true posterior is essential. DR2 now does so and charges equality at a stopping frontier meeting every path. A fair independent first read followed by a fair parity pair leaves residual $\ln2$ on both children; taking just one child retains weighted residual $(\ln2)/2$, not $\ln2$. The partial-antichain inequality in the revised text is the correct replacement for the earlier potentially overbroad “disjoint frontier.”
3. **Unknown law.** DR4 now includes reports in a common witness. BK2a has equality for a compact convex ambiguity class with the specified fixed root and private mixtures. No similar implication is automatic on a nonconvex family, with pure witnesses only, or if the adversary can select the law after seeing the draw.
4. **Log scoring.** BK1 freezes the denominator at the starting prior and excludes discarded states. BK8's optimized values need not be attained by positive reports at a posterior with zeros. BK8e, in contrast, exhibits an actual strictly positive common report. No transfer of the oracle's access to a common acquisition policy or common reports is justified.
5. **Application of a conditional bound.** ED3a–b use the same transcript for decisions and editing and condition on the initial context. The earlier pooled-prior pitfall is removed. The radius guarantee is for a mean signed response with independent bounded blocks; substituting a shared ambient norm, a different acquisition plan, or pointwise realization of the latent bit changes the question.

## M1–M5a: necessity, rates and the four-label optimum

**M1–M2.** With independent encoder coins given the row, the joint row-label measure is the sufficient object and both disintegrations in M2 are normalized. For a question-dependent posterior, mixing at the label and then conditioning on the question is equivalent to using the question-updated weights with the per-row conditional laws; use the question likelihood exactly once. The pathwise versus kernel distinction above matters even on a one-row space. Conditional independence from a pre-generated environment does not justify ignoring an intervention; separate response kernels in the proof handle this. On a fixed finite history tree, consuming a random tape in advance preserves all feasible mixtures allowed by the protocol.

**M3.** A minimal conflict has a witnessing question. Every proper subset admits a response for that very question, so the affine-dependence contradiction applies inside a simplex of dimension $|A|-1$. The sharp refusal column really is constant: at action $k$ both types of row have raw cost $1/2$. Projecting a cell at each position is necessary because the other questions can be fixed independently. Product primal/dual weights certify the fractional value; greedy charges bound each box separately; first-coordinate multiplicities prove the ceiling recursion, which can be stronger. For five symbols, take five actions covering adjacent pairs around a cycle with zero excess and cost one otherwise. Fractional weights $1/2$ on edges and vertices certify $T=5/2$; three labels are needed at one position, and $2L_2\ge5\cdot3$. The script gives eight boxes, so equality holds at length two. This is not a claim about a global budget coupling multiple labels.

**M4.** The projected-majorant argument needs a *finite* set of generating points, not one reproduction for every point of a continuum. Full-rank active systems in the bounded original polytope provide it, with disintegration by finitely many independent bases. Mapping each table through this random finite index can only lower information; implementing tables can only lower mean distortion. The causal converse constructs a valid, input-dependent question word; the current table depends on the label and past rows, not on the sampled actions. The iid chain rule and a uniform time index then give the desired converse. In the achievability proof round down and restore at zero cost, which handles $D=0$ without introducing a continuity hypothesis on $R_1$. Finite alphabets bound altered counts uniformly in the type. The modal count-vector argument is now on positive support. The union bound over type classes gives a per-word code rather than merely an average under the optimizing source. The block argument for a joint decoder is a regularization, not a single-letter assertion. In the five-cycle example the uniform row has residual entropy at most $\ln2$ at zero risk. Choosing an incident edge uniformly gives conditional edge entropy $\ln2$ at every row and output entropy at most $\ln5$, attaining the minimax rate $\ln(5/2)$.

**M5a.** The high and low triples computed from the eight likelihoods are $(0,3/4,5/16)$ and $(1/32,3/32,0)$. The original $11/64$ mean example was a valid count witness but not distortion-optimal. My stronger lower bound uses the associated $4\times4$ high-high square. Two words differing in both coordinates have a question pair giving pair-average cost at least $5/16$ per position. Every permissible subset below that mean threshold lies in one row or column. The script also excludes all size-five subsets, finds eight size-four possibilities and exactly two unlabelled four-cell partitions. Thus at a hypothetical mean $D<15/88$ all four labels hold parallel full rows up to transposition.

Fix any question pair. At each such label the first high cost is at most $\eta=2D-5/16$ by testing a worst second high. Its matching probability is therefore at least $1-16\eta/5>10/11$. Each second high costs at most $5/16+\eta$ and, by averaging with an opposite bit, at least $5/16-\eta$. A mismatched low-first/high-second assignment would give a first cost above $15/176>2\eta$ on a separating question. All low-first/high-second words must consequently follow their own first index. The first low cost now exceeds $5/176$; some second high costs at least $5/16$. This is impossible. Matching the first bit with probability $10/11$ and otherwise refusing, then always refusing the second, gives first cost $5/176$ on either type and worst mean $15/88$. No independence of the two randomized decisions was needed.

## DR1–DR6 and ED3: proof checks

**DR1 and DR1a.** The upper separating functional has strictly positive last coefficient by testing the point in the same section; the lower version reverses it. This handles endpoint slopes by limits. Mean constraints already imply mass one, so keeping mean and information has rank at most $m+1$. A feasible perturbation with both signs cannot change the objective at an optimum. Splitting within the zero-regret face to its vertices raises KL, establishing the threshold. For a simplex and two unit loss columns the chord
$$
H(x)\ge (x_1+x_2)h\!\left(\frac{x_1}{x_1+x_2}\right)\ge 2\ln2\min(x_1,x_2)
$$
is tight only at pure states or the midpoint of the first two vertices. With uniform prior and conditional entropy $(\ln2)/m$, equality forces midpoint mass $1/m$, residual vertex masses $1/(2m)$ each on the first two and $1/m$ elsewhere. Thus all $m+1$ posterior atoms are necessary; the channel weights are positive and normalize, checked for $m=2,\ldots,12$. The script also tests the strict chord on a four-class grid.

**DR2.** The TV bound uses the oscillation of a difference column, not the maximum raw loss. With positive competitor margins, optimizing the quadratic domination gives the denominator $8m_a$ after Pinsker. On a convex domain the balancing posterior exists because of relative interior; its KL cost is second order in the small mixture weight. In the binary $p=1/3$ example the exact $\Gamma$ is $1/\ln2$: exponentiating the difference column gives the factors $1/2,2$, weighted mean one. Put mass $w$ on $2/3$ and the remainder on $(1/3-2w/3)/(1-w)$. The difference $I-\Delta\ln2$ equals the remainder-weighted KL of that latter point, at most $w^2/[2(1-w)]$ by $\ln x\le x-1$. Even the cap $\ln4$ contains the sequence. The infinite-slope tie statement is correctly restricted to distinct optimal columns on the whole simplex. The information continuity estimate uses the actual TV or an upper envelope over its possible range, never an unjustified monotonicity of binary entropy. Taking a union over worlds only after each tree hull preserves what the reader knows.

**DR3.** The entropy chord and Jensen give the two opposite error inequalities. A folded two-point posterior attains the Jensen side, a mixture of the endpoint and kink laws attains the chord or the zero-gain segment. Under a finite cap both one-sided excess moments fix the minimum opposing masses. The two entropy perspectives are concave; clipping the global equal-folded-mean contact is valid. The script tests a genuinely clipped contact: $p=1/4$, $B=\ln6$, $t=1/50$, so the interval is $[1/19,2/3]$ and the unconstrained upper-side weight is below the permitted lower endpoint. For substitution, writing $r=h^{-1}(H)$ reduces the maximization to $(h(r)-d)/(2\ln2)-r$ on $r\ge h^{-1}(d)$; the stationary point is $1/5$, and the sign cutoff is $\ln(5/4)$. This does not say that refining one experiment increases unrefused Bayes error.

**DR4 and DR4a.** Nonnegative disposal, positive total count and a finite continuation list are essential to closure of the cone. The separating payoff multiplier cannot vanish because each proposed resource vector is nonnegative. Complementing the stop-set inclusion gives the strict continuation implication in the reverse direction. Positive scalar count metrics give thresholds; permitting a weak tie does not rescue a failed all-price inclusion, because increasing every price slightly makes a weakly profitable risk action unprofitable while preserving a strict information gap. At a single observed price this perturbation is not allowed. For unrestricted experiment menus, compensating two mixtures of the same barycenter at the same point gives annihilation of all affine dependences. Strict KL convexity on a nontrivial line excludes the required affine relation for finite loss tables.

A stronger requirement, transfer of **each** positive-information-net tree at **all** prices, is equivalent to $J_j\ge I_j$ separately: a uniform price per resource strictly between the two ratios defeats any violating tree. A fair bit and two independent-given-target BSCs of error $1/4$ give a concrete distinction. Put $g=\ln2-h(1/4)$ and $u=h(3/8)-h(1/4)$. Under $\lambda=(1/4)/g$ a forced first read gives $I=J=g$; the second adds $u$ in information and no classification gain, as disagreement ties. Thus every tree is dominated by a combination of the one-read vectors at **address** prices. Nevertheless $2/25<u<g<4/25$, so at identical prices $2/25$ the unique optimal read count for information is two, and that plan has strictly negative risk net. The script enumerates both first choices and each subset of outcomes at which the second is read. The sign of a node and safety of its executed subtree are different propositions.

**DR5.** For positive coverage $w/a\le w+(1-a)c$ follows from $w/a\le c$; it is not a comparison with $w$ alone. The entropy-minimizing capped vector and the concavity on each cap interval justify taking the lower convex envelope. Each distinct listed breakpoint is actually exposed: the reciprocal breakpoints lie on the strictly convex curve $-\ln(1-u)$, and $H(v_c)\ge-\ln(1-c)$ by the largest-coordinate bound, which only raises the last secant. Jensen on the two initial groups gives equality of their means until the first group reaches its cap $x_0$, then the second group bears the remaining error. Aligning one maximum and permuting its tail gives $b(u)$, and mixing with unrestricted permutations reaches $b(x_0)$ for $u\le x_0$. The two-group entropy plateau is attained for every strictly positive feasible information amount: the refused group contributes an interval open at zero and the answered group a closed interval starting at zero. For $F=0$ omit the first of these; for $H_*=0$ there is no positive feasible amount. The script tests five classes, $c=7/10$, $x_0=4/7$, both internal reciprocal breakpoints, and strictly refused parents approaching the boundary. For the frozen fair/refused subclass the upper bound on converted mass binds at low information and the terminal entropy chord binds at high information. Dividing by $a_0+b$ is monotone in the stated direction on each branch. There is no claim that the unrestricted plateau can be reproduced from an arbitrary fixed prior.

**DR6.** At fixed coverage and wrong mass, the possible entropy intervals over the refused mean form a connected union by continuity of both ordered endpoints. Jensen's upper endpoint increases with $w$ even when the mean cap binds, because the two folded means are ordered. The chord minimum at refused mean $c$ yields the proposed largest candidate; decreasing it cannot fix an upper-entropy failure. This needs both tie choices. For example $p=2/5$, $c=1/4$, $a=1/2$, $w=0$, $H=h(c)/2$ is possible with a refusal at the tie but impossible with mandatory answering there. At $a=0$ wrong mass is defined, not a conditional answered-error ratio.

**ED3.** The support separator has positive score coefficient even when the protection radius vanishes, since the zero edit is feasible. Conditional signed mean yields a symmetric scaled copy of the protected ellipsoid; proportional alignment attains every point, not merely each support separately. For the context allocation in ED3b, clamp remaining error at $r_w^*=\min(e_w,t)$. For $r_w\le e_w<t$ the tangent slope $h'(e_w)$ exceeds $h'(t)$ but multiplies a nonpositive difference; hence the printed inequality has the correct sign. Constant or revealing endpoint channels handle the zero-derivative and infinite-derivative cases. The opposite bound is attained by a common chord-mixture fraction across contexts, distinguishing the zero-gain region from the region below its entropy threshold. The independent check uses nonuniform weights, a resolved context, two levels on opposite sides of the chord threshold, and a genuine fractional sign on a conditional-median tie. This does not audit nonlinear radius formulas beyond the stated interface.

## BK1–BK9: change of law, stopping and indistinguishable worlds

**BK1.** For a deterministic tree and fixed finite report assignment, tilt each conditional word law separately, never the state prior. The equality defect is $\lambda$ times a nonnegative KL. A transcript tilt extends to full words by leaving the reference residual law unchanged on every terminal cylinder. Conversely the child choices are jointly feasible because the cylinders are disjoint, with the address selected before splitting over states. Optimizing over strictly positive reports gives a supremum at a posterior with zeros; the finite tilt is applied before taking that supremum. Independent coins are fixed first. The decision and information increments telescope only with the starting denominator frozen. Rearranging the priced bound gives the direction and the division in BK1b even if some actual rows are not dominated (infinite KL then gives a vacuous cut).

**BK2.** The support-restricted row simplices are compact, so the extended epigraph/hypograph used for separation is closed despite its unbounded slack coordinates. At the prescribed marginal and KL coordinates a feasible payoff exists, forcing a positive separating payoff coefficient. A zero KL price can be approached from above because the reference support is finite. The private-mixture identity follows from the finite subcover and a nonnegative normal separating the finite payoff image from a downward orthant. A robust lower bound must average the payoffs before exponentiation. The script constructs tilts with nonzero prices on both marginals. It also tests a three-way example: the first address commits to guessing the sum of three ternary symbols modulo three; finishing earns one for correctness and early termination loses one. Three fixed-sum laws have identical singleton and pair marginals and cost $\ln3$. No pure first address guarantees a positive value. A private uniform mixture guarantees $1/3$ against every law; the product law caps that value. This tests an actual distinction of quantifier order.

**BK3–BK4.** At positive histories subtracting the KL to the updated conditional product gives the sum of unread singleton discrepancies. Splitting at a selected column instead gives the one-step charge plus the next residual. Conditioning on a cylinder and then on its target adds, not subtracts, the posterior-divergence cost in the event lower bound. The optimized event expression is $-\ln(1-u+u e^{-x})$, so finite inversion needs $u>1-e^{-\delta}$, strictly. For BK4 the one-step information upper bound drops an output KL with coefficient $u\ge0$. Splitting at the frozen column row leaves the positive price $\lambda-u$; the pathwise choice of the largest positive scores is an upper bound conditional on the target, not a strategy that grants the reader its value. The terminal residual belongs on the left. At an interruption the charged and residual terms use the same actual law.

**BK5–BK6.** The curvature ratio of $f_{1+\eta}$ to $f_{1-\eta}$ is $(1+\eta)x^{2\eta}/(1-\eta)$. In the negative-power log bound the sign reverses. Comparing the actual row to the normalized geometric row gives $d^-\le g+(1/\eta-1)e$. The output-divergence difference satisfies $\sum_tq_tg_{it}\le\Delta_i+a_i$, hence the extra row contribution is at most $(C_\eta/\eta)\sum a_i$. Adding the path charge gives $1+(1+C_\eta)/\eta$, not a separate full budget per step. The greedy comparison appends a simulation on the same word for purposes of the inequality, not as a legal $k$-read policy. Restricting to the union of the competing tree's addresses works because its unused coordinates can be forgotten in total correlation. When conditionally independent, no lower row likelihood is required. The paid first step must use its true gain and leaves residual $R-a_i$ in expectation. BK6 keeps the reference mixtures frozen before that step, and applies a positive part only to optional, not forced, value. Child intervals refine monotonically when intersected with earlier bounds.

**BK5b–c.** The mark must keep its identity for each rare state individually; grouping them into a single unobserved undifferentiated state could lose information inside that group. For retained states the chain expansion is of their weighted KL to one common output experiment using all states, not of a sum of information increments restricted after observation. The $d^+$ estimate extends through zero by integrating on the open segment and taking limits. The discarded states are restored to the nonnegative $g,e$ sums only after the $d^\pm$ comparison. With $K=\varnothing$ only the mark is needed. The near-one factor $C$ in the revised text follows from $\ln C\le3\eta+2\eta\ln(1/\theta)$ for the specified small $\eta$. The script uses retained sets of every size from zero to three, state-specific emission symbols, actual posterior row changes and a positive residual with previously unobserved correlations. The selector construction in BK5c is exact: after an initial miss the selector gain is at most $q\ln(d/(d-1))$, whereas each remaining indicator carries $(q/(d-1))\ln(1/q)+O_d(q)$ information. Equal-valued greedy choices do not change the limiting ratio. Holding $d>2/c$ fixed makes every sufficiently small budget attainable and proves the printed liminf. A strengthening with strictly positive rows and explicit prior dependence is given below.

**BK7.** A predictable centered bounded score has log MGF curvature equal to tilted variance, at most $L^2$. Compensating per *first* visit lets the actual expected distinct count enter the inequality. Reference conditioning on the word-dependent side record instead of charging its conditional KL would not work. For replay the true flags may depend even on unread coordinates; conditionally independent draws allow the union probability formula, whereas the reference flags are independent of the word. The KL chord using $d(0\Vert q)=\theta$ and $d(q\Vert q)=0$ has the correct direction because $p/q\ge h$. Subtracting the flag marginal KL controls the remaining conditional word KL; zero prices require no division. The script uses overlap, a score depending on an occasionally unread bit, and a zero-price flag. In the two-bank sum the conditional and marginal entropies subtract exactly twice the joint entropy; the independent message tape permits the $n\ln2$ lower bound. The two-direction estimate uses Cauchy–Schwarz, not independence of overlapping visits. The displayed sampled-list application is at one time and does not alone establish a dynamical archive lower bound.

**BK8–BK8c.** A short adaptive transcript is a cylinder after fixing the tape; its posterior is the prior. The branch index is paid for in the first column and no hidden index is revealed to the reader. Unconditionally the column law is a product, so conditional total correlation equals the full information. Cyclic invariance lets the constructed shifts preserve every requested Bayes gain, not just entropy. The lower cost is sharp at the specified activation probability, not at arbitrary wasted costs. For the log optimum it suffices to minimize activation at each $J$; for the refusal optimum project KL to a maximizing class at each improving leaf and then apply Jensen conditionally. If the threshold equals the maximum no strict improvement occurs; any positive candidate uses $x>t_0$. The ternary tangent at $2/3$ has slope $\ln4$, value $(\ln2)/3$, and the paid optimum $7/120$.

**BK8d–e.** At the hidden twin every $k$-read transcript has uniform posterior. Since the *unconditional* observation laws coincide, a common policy has the same completion probabilities in both worlds. For regret, the coefficient replacing the hidden-world loss is $c_1$ with an oracle after the first read, $C$ with a common tree but world-specific reports, and $D'=C+a(t_0-1/m)$ with common reports. The last case must count only completions that answer. The independent script optimizes weighted expected gain directly on all branches of the ternary contact. At mixture weight $b/(V+b)$ on the visible world for each corresponding coefficient $b$, the optimal mixture gain is zero. Mixing stop and the visible plan attains the dual lower bound $Vb/(V+b)$, giving $7/400,21/640,91/2400$.

For common **positive** log reports let the active visible posterior be a shift of $x\ne p$. At world weight $z$ the completed posterior is a shift of $p_z=(1-z)p+zx$. The optimal mixture gain is $[f(z)-C]_+$ with $f(z)=aD(p_z\Vert p)$, since completion on a conditional fraction $q$ costs at least $qC$ and earns at most $qf(z)$. For $V=f(1)-C>0$, the mixture lower bound on minimax regret is $zV-[f(z)-C]_+$. Strict convexity on $[0,1)$, $f'(0)=0$ and $f'(1-)>V$ give an interior maximum at the larger of the two contacts $f(z_0)=C$ and $f'(z_1)=V$. At $z_*$ choose the visible tree with probability $q=V/f'(z_*)$ and otherwise stop. This is a best response to the mixture since nontrivial mixing implies $f(z_*)=C$. The difference of the two world gains is exactly $qa\sum_i(x_i-p_i)\ln(p_{z_*,i}/p_i)=V$. It equalizes regrets using only positive reports. For a point posterior on two states the cost-free case has $z_*=3/5$, $q=1$, value $\ln(5/4)$; the paid example has $a=1/2$, $C=f(3/5)$, $q=h(1/5)/\ln2$, value $3h(1/5)/10$. The script solves the weighted Bellman problem independently rather than assuming a fixed optimal first address.

**BK9.** The one-sided logarithm bound has the correct sign for negative $y$. Adding the four upper numerators gives 30925, and subtracting the least permissible first price gives $-163/40000$. The three conditional equality probabilities for the shared-sign pair are $43/50,7/50,7/40$; twice their weighted variance is $1466979/8000000$, leaving $666979/8000000$ after the largest two prices. The independent implementation starts with integer atom masses, computes unnormalized entropy $N\ln N-\sum n_t\ln n_t$ on every cylinder, and uses raw-mass increments and raw-mass costs, without forming a rounded posterior. Counts of profitable cylinders are $24/15,82/76,46/41$ and of myopic mistakes $0/0,11/12,4/5$. The on-path probabilities are $0,1,1/40$. At each of the $9+6+5$ switching cylinders every genuinely multiread continuation has strictly negative gain at the best one-step threshold, tested separately on each nonempty set of child branches. The ordering of the at-most-one-read plans then proves the price tie. These counts do not measure answered-error rates.

## Optional sharpening beyond the reviewed manuscript: the joint cutoff

This section is **additional** mathematics. It is not required for any earlier conclusion. It explains when a uniform $\delta\ln(1/\delta)$ penalty remains necessary and when it falls to order $\delta$.

Fix two target states, horizon two, arbitrary finite alphabets and arbitrarily many finite ports. Let $0<\pi\le1/2$ be a lower bound on both prior probabilities, $0<d_0\le1/2$ a cap on conditional total correlation, and $0\le B\le\infty$ a cap on the one-column log-likelihood diameter, allowing holes at $B=\infty$. Write
$$
E_c(d_0,\pi,B)=\sup [cO_2-G_2]_+
$$
over these experiments and all maximizing greedy tie choices, with zero costs. For every fixed $0<c<7/16$,
$$
\boxed{\quad E_c(d_0,\pi,B)=
\Theta_c\!\left(d_0\left[1+\min\{B,\ln(1/\pi),\ln(1/d_0)\}\right]\right).\quad}
$$
The constants are uniform in the three displayed budgets. No optimality of the upper cutoff $7/16$ is asserted. The lower construction at growing minimum works for every fixed $c>0$, depending on $c$ through the finite alphabet size.

### Upper bound

The diameter and budget cuts follow from BK5a and BK5b, respectively. For the first choose $\eta=a/(2+B)$ if $B$ is finite; for the second choose $\theta=d_0/2$ and $\eta=a/(2+\ln(1/\theta))$. By taking $a>0$ sufficiently small, the factor in either row estimate is at most $1+\epsilon$ for any fixed $\epsilon>0$, with $b=O_\epsilon(1+B)$ or $O_\epsilon(1+\ln(1/d_0))$. In the second case the mark bound has order $d_0(1+\ln(1/d_0))$. Here $\rho_2(4)=7/16$. Take $\epsilon$ small enough that $\rho=\rho_2(4(1+\epsilon))>c$.

For the prior cutoff let $p$ denote the prior vector. In the proof of BK5b keep the actual mark entropy $H(M_h)$ at a prefix with posterior $q$. Choose $\theta=t\pi^2$ with $0<t<1/4$. At every marked rare coordinate $q_i<\theta$,
$$
q_i\ln(q_i/p_i)+p_i-q_i
=p_i[1-v(1+\ln(1/v))]\ \ge\ \pi/4,
\qquad v=q_i/p_i\le1/4 .
$$
Use the limit at zero and $1-(1+\ln4)/4>1/4$. Every other contribution in this representation of KL is nonnegative. The mark entropy is at most the number of rare states times $\theta(1+\ln(1/\theta))$. Consequently
$$
H(M_h)\le\frac{4\theta(1+\ln(1/\theta))}{\pi}D(q\Vert p)
\le\kappa D(q\Vert p),\qquad \kappa=4t(3+\ln(1/t)).
$$
The last bound uses $\pi\le1$ and $\pi\ln(1/\pi)\le1$. The prefix expectation of this KL is $G_j$. With $\eta=a/(2+\ln(1/\theta))$, the retained-state cut has row constant at most $1+\epsilon$ and $b=O_{\epsilon,t}(1+\ln(1/\pi))$. Repeating the appended-tree comparison gives
$$
O_2-G_j\le 4(1+\epsilon)(G_{j+1}-G_j)+b d_0+\kappa G_j,\qquad j=0,1.
$$
Use $G_j\le G_2$ in the last term and iterate. This yields
$$
G_2\ge\frac{\rho}{1+\rho\kappa}(O_2-bd_0).
$$
Choose $t$ small enough to keep the prefactor at least $c$. Taking the least of the three valid penalties proves the upper bound. This proof would fail if the posterior floor at every reached node were silently replaced by the initial prior floor.

### Matching lower bound

Put $L=\min\{B,\ln(1/\pi),\ln(1/d_0)\}$. For bounded $L$ use two fair independent bits with target their parity through independent binary noise chosen to give information $d_0$, and an independent decoy. This is possible since $d_0\le1/2<\ln2$. All columns have diameter zero, conditional total correlation is exactly $d_0$, the two useful reads give $O_2=d_0$, and a greedy tie beginning with the decoy gives $G_2=0$. This explains the explicit tie quantifier.

For large $L$ fix an integer $d>\max(3,4/c)$ and set
$$
p=\max(\pi,d_0),\qquad s=d_0/(4dp),\qquad e=s/[d(\exp B-1)]
$$
with $e=0$ for $B=\infty$. Take $T\sim{\rm Ber}(p)$ and an independent uniform selector $J$ on $d$ sites. Readable columns are $J$ and $d$ indicators $Y_i$, conditionally independent given $(T,J)$ with
$$
P(Y_i=1\mid T,J)=e+s\mathbf1_{\{T=1,J=i\}}.
$$
Here $0<s\le1/(4d)$ and $0\le e\le s$ for large $L$. For finite $B$ the likelihood ratio on a one is $(e+s/d)/e=\exp B$, and the reverse ratio on a zero is at most two. Thus the actual diameter satisfies the requested cap, with strictly positive rows for finite $B$.

Let $r=s/(1-e)\le2s$. These observations can be generated by an independent Bernoulli-$r$ activation of the unique true indicator followed by independent false positives of probability $e$ on zeros. The exact conditional total correlation $\delta$ is
$$
\delta=p\,d I(J;Y_i\mid T=1)
=p[d h(e+s/d)-h(e+s)-(d-1)h(e)] .
$$
To see the first equality, the panel is independent given $(T,J)$ and the selector itself is observed as a column. Revealing the independent activation upper-bounds the one-indicator information by $r h(1/d)$. Hence $\delta\le p d r h(1/d)\le d_0$. Reading the selector and then its designated indicator gives
$$
O_2\ge h(e+ps)-h(e)-p[h(e+s)-h(e)]\ge ps(L-\ln4-1).
$$
Indeed $e/s\le \exp(-B)$ for large finite $B$, $p\le\exp(-L)$, and $1-e-ps\ge1/2$. Integrate the decreasing derivative of $h$ up to $e+ps$ to obtain at least $ps\ln(\exp(L)/(4s))$ in the first difference; the other entropy increment is at most $h(s)\le s(1+\ln(1/s))$.

Greedy must start with an indicator $Y_i$, since that gain is strictly positive and the selector's is zero. At each child every other indicator has the same conditional gain. For a fixed $j\ne i$, upper-bound the maximum at that child by the sum of the other-indicator and selector gains. Since $T,J$ are independent,
$$
G_2\le I(T;Y_i,Y_j)+I(T;J\mid Y_i)
\le I(T;Y_i,Y_j)+\delta/d .
$$
The last inequality follows by expanding $I(J;T,Y_i)$ in both orders. Before false positives the pair conveys just whether a hit occurred; the index of a hit does not further inform $T$. Data processing therefore gives
$$
I(T;Y_i,Y_j)\le h(2pr/d)-p h(2r/d)
\le (4ps/d)(\ln(1/p)+1).
$$
Alternatively, for finite $B$, compare to the pair law at $T=0$ and use convexity over selector values. Only two of the $d$ possible addresses change one marginal, so
$$
I(T;Y_i,Y_j)\le(2p/d)D({\rm Ber}(e+s)\Vert{\rm Ber}(e))
\le(4ps/d)(B+\ln d).
$$
The second term of the binary KL is nonpositive, $e+s\le2s$, and $1+s/e\le d\exp B$. Taking the smaller bound gives
$$
cO_2-G_2\ \ge\
ps\left[(c-4/d)L-c(\ln4+1)-(4/d)\ln d-2h(1/d)\right].
$$
Since $ps=d_0/(4d)$ this is at least a positive constant times $d_0 L$ once $L$ exceeds a constant depending only on $c$. Use the decoy construction for all smaller $L$. This completes both sides with no assertion that a fixed alphabet of two or a prescribed prior achieves the same unrestricted lower construction.

The independent certificate tests three different active cutoffs with exact $p,s,e$, two alphabet sizes, and independently evaluates the conditional information of every available type of action after each first outcome. It also tests the rare-state entropy charge and the separate clean and noisy pair bounds. The finite tests do not prove the asymptotics.

## Remaining editorial scope

No blocking proof change remains at the reviewed hashes. If editing further, in DR2 write “omit all competitors identical to the baseline on its support, and take the maximum over the remaining competitors, with bound zero if none” to avoid a possible $0/0$ reading. In BK1 one may state explicitly “the supremum is over deterministic trees; any independent tape is fixed before the tilt and averaged after it.” In M4 “for each projected **generator** fix an implementing table” is more precise than “for each projected point.” These are clarifications, not changes to the results. Use the optional joint-cutoff statement only with its displayed minimax, tie and prior-floor quantifiers.

