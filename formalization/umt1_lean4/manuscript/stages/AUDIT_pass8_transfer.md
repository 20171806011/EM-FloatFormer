# Pass 8 · Does an information certificate authorize an action?

**Disposition: pass under the specified quantifiers.** I found no counterexample to the stated transfer, stopping, ambiguity or blind-lift results. In particular, the right object for two-way transfer of **stop signs** at a fixed node and every nonnegative price is the resource/payoff cone, not a pointwise equivalence of gains. There are stronger tests for a tree that is actually executed. I give an independent derivation and a second separating example below. I do not infer a change in a conditional answered-error rate from an empirical change in wrong mass.

## Review boundary

I used these staged texts, fingerprints being the first 16 hexadecimal digits of SHA-256 before any follow-up edits:

| Text | Fingerprint | Focus |
|---|---|---|
| [Master](M1_master.md) | B006145CF207A76B | Common archive, transcripts, conditioning and A72 scope |
| [Transfer](M1a_transfer.md) | A420B776881F8D4A | DR1–6, especially DR4, DR4a and DR5 |
| [Bellman](M1b_bellman.md) | CD8B4A7EA6CE17B6 | BK1–4, BK6–7, BK8 activation and BK9 witness |
| [Blind](M1c_blind.md) | 8A38582D0ED3826B | BL1–6 |
| [Abstract](M5_opening.md), [Chinese guide](M5_cn_guide.md), [recovery](M5_synthesis.md) | B9991E859233E365, 591CAF57AC4169B2, D73E82ABB5135CF8 | Check what the reader is actually promised |
| [README](../README_UMT.md), [ledger](../UMT_ACCEPTANCE_MATRIX.md) | 9A0A2529B3B199B4, 227882C36BBCFB1D | Transfer, blind and ambiguity entries |

I examined the use of BK5 inside the paid bounds, not every proof of the greedy constants, and the overlap/drift cut of BK7, not the full AR law. I did not consult unfinished upstream work, rerun training, infer source data not printed here, or edit the production manuscript or certificates.

## 1. Fixed experiment, posterior section, or all compatible laws?

1. In M2 the table split conditional on a fixed tape is invertible by positive row mass. Rowwise constraints must use the induced conditional probabilities, not an extra mixture over hidden rows. Gains in M5's synthesis are understood for a **completed design**, i.e. the split together with the chosen acquisition policy. The bare archive alone cannot determine an adaptive gain. A72's 11/64 is a feasible example, not the sharp value at four labels. The lower proof of 15/88 fixes both questions when using a marginal of a joint report. The high-high grid must be partitioned into four parallel lines; the pressure from opposite second questions is really pressure from opposite **rows at the same question**, which suffices.
2. For a prior on its positive support and old Bayes action, regret is a nonnegative maximum of linear functions, one of which is zero. Its expectation vanishes precisely on the old closed action cell almost surely. On the compact posterior set the hull has coordinates for posterior means, KL and regret. At a section extremum, preserving the posterior mean and KL preserves mass as well. The perturbation has at most $m+1$ independent equations; both small signs are feasible, proving the stated support bound. This is obtained **before** any requirement on a fixed observation table. The DR1a midpoint/vertices witness forces all $m+1$ by the strict entropy chord, including $m=2$.
3. Under a product model, a positive adaptive cylinder has likelihood ratio the product of its fresh row ratios; coin factors do not carry target information. For dependent rows the conclusion about path diameter is false even when every singleton has diameter zero. DR2 uses divergence to the product and total variation on the *joint stopped law* instead. Its Bayes-risk perturbation follows by reusing one decision map, not by equating the two posteriors. Its conditional-entropy bound permits different residual distributions under the common-part flag. One must not replace the actual variation by a larger number inside a nonmonotone entropy expression without maximizing on that interval. The text provides for this.
4. A single compatible table and observed randomization permit a convex hull of tree vectors. The union over tables is outside that hull. BK2a addresses a different experiment: an unknown law and one private policy mixture. Exchanging the two orders or exponentiating each private draw separately would give the adversary extra information. Both errors are avoided. DR3's capped binary test uses distinct upper and lower tail masses around one half. The unbounded-cap binary maximum follows from Jensen in the folded error, the minimum from its entropy chord. DR6's two-chord test allows both actions at a tie and is not a direct substitution into DR5.

## 2. Price tests, trigger safety, and the actual plan

At one fixed node assume the DR4 finite list of nonempty trees, optimized terminal reports, prices $p\ge0$ in nats, decision tariff $\lambda p$, $J_j=\Delta_j/\lambda$, and visit counts $n_j$ satisfying $\mathbf1\cdot n_j\ge1$. Scores in this section are thus measured in common scaled units. Let $S_F$ be the price set for stopping. In the following additional checks I use only finite-dimensional separation, not a numerical LP solver.

**Stop-set inclusion.** For $n\ge0$ define
$$
 T_F(n)=\max\left\{\sum_i b_i F_i:\ b\ge0,\ \sum_i b_i n_i\le n\right\}.
$$
The coefficients are bounded by $\mathbf1\cdot n$. For any $p\in S_F$, $T_F(n)\le p\cdot n$. Conversely separate $(n,T_F(n)+\epsilon)$ from the closed cone of dominated pairs. Free disposal forces a nonnegative resource normal and nonpositive payoff normal. The latter is strictly negative since $n\ge0$. Normalize it to $-1$ to get a price in $S_F$ with bill below $T_F(n)+\epsilon$. Thus $\inf_{p\in S_F}p\cdot n=T_F(n)$. The exact worst missed decision net while the information sign permits stopping is
$$
 \sup_{p\in S_I}\max(0,\max_j[J_j-n_j\cdot p])
       =\max(0,\max_j[J_j-T_I(n_j)]) .
$$
This is zero precisely under DR4. Swapping the scores gives the reverse inclusion by complements for strict continuation. These statements test the **existence** of a profitable plan. An incomplete interval certificate makes a claim only on its trigger prices; imposing the all-price cone test is not necessary off those prices. Compactness gives a strict positive minimum only for a continuous value on a nonempty compact law class; BL4 illustrates why strict pointwise positivity alone is different.

**Additional check: execution of a maximizing plan.** Between the stop-set test and DR4's stronger requirement for *every profitable witness*, consider the price cells
$$
 P_j=\{p\ge0:I_j-n_j\cdot p\ge\max(0,\max_i(I_i-n_i\cdot p))\},
 \qquad P_j^+=P_j\cap\{n_j\cdot p<I_j\}.
$$
Ignore $j$ with empty $P_j^+$. For the others set $b_j=\sup_{P_j^+} n_j\cdot p$. It is the maximum on $P_j$: mix a strict point with any boundary point, and truncate prices to a constant larger than all ratios $I_i/n_{ia}$ for positive entries. Such truncation neither changes the bill of the active tree nor makes a competitor using a truncated coordinate profitable. This leaves a compact maximization. Therefore:

* Every information-maximizing strict witness is weakly safe at every price iff $J_j\ge b_j$ for each retained $j$. The worst negative normalized net, as a nonnegative harm, has supremum $\max_j(b_j-J_j)_+$, interpreted as zero for no such witness.
* For strict safety also exclude equality at an attained point of $P_j^+$. If $b_j<I_j$ the maximizer is strict and equality fails; if $b_j=I_j$ the equality is harmless under the **strict** trigger.
* To be decision-optimal, not just safe, the active strict cell must be contained in the corresponding decision-optimal cell. If only the first address is authorized, use the union of decision-optimal cells with that first address instead. Handle STOP separately. These tests are direct evaluation of the affine net on the indicated cells. A random mixture attaining the maximum uses maximizing deterministic trees almost surely.

**A second separation.** For two conditionally independent signals of the same binary crossover $q$ at the fair prior put $g=\ln2-h(q)$, $u=h(2q(1-q))-h(q)$ and $\lambda=(1/2-q)/g$. After the first reply a second signal has extra information $u$ but zero expected error improvement, since disagreement is an exact tie. Reading address 1 and sometimes 2, with second-read probability $b$, thus gives $I=g+bu$, $J=g$, bill $p_1+bp_2$. Both stop sets are $p_1,p_2\ge g$ because $0<u<g$. For an information-maximizer with $b>0$, comparison with each single-read plan gives
$$
                p_2\le u,\qquad p_1\le bu+(1-b)p_2\le u .
$$
Consequently every strictly profitable information-optimal tree is safe when $2u<g$, including the reversed address order. At $q=1/16$ this happens, although the pair at $p_1=p_2=1/4$ is individually information-profitable and strictly risk-harmful. The pair is **not** information-optimal there. Conversely at $q=1/4$ the manuscript's $p_1=p_2=2/25$ forces the pair and it harms net decision value, confirming DR4a. These examples distinguish three requirements, not three descriptions of the same event.

**All positive histories.** Under BK1's nonrepeated addresses, optional stop after any read, no coupled restrictions on future actions, and independent choice of each nonnegative address price, agreement of the two exact signs at *every possible positive history*, including histories off the optimizing path, for *every* tariff forces each one-step decision gain to equal $\lambda$ times the one-step information. At a fixed history price every other available address above $\max(\ln m,L/\lambda)$; at the first proposed purchase of any such address, stopping beats any continuation conditional on that node under either score. Varying the remaining price thus equates the two one-step thresholds. Conversely summing the common one-step gains on visited prefixes proves equality for every tree by telescoping. This argument does not apply to a single uniform scalar tariff, restricted tariffs, coupled acquisitions, a partial interval trigger or only the root. In DR4a it fails already on a child: one remaining read has positive information and no decision gain.

## 3. Refusal: the numerator and the denominator

* The constrained entropy minimum at fixed error uses the filling vector, not necessarily a binary vector for $c>1/2$. Transferring mass up to the largest permitted coordinate cannot increase entropy. The filling vector varies affinely between breakpoints, so the finite lower convex envelope on $[0,c]$ indeed gives the best lower bound **in expectation**. Refused leaves obey the same bound at $c$ by nesting.
* With terminal clipped Bayes error $U$, retaining the old decision bounds its initially answered conditional mean by $x_0$. For the other group it is bounded by $c$. Minimizing the convex-envelope cost at fixed total mean therefore gives equal means up to $x_0$ and saturation thereafter. If $a>0$, then $w/a\le c$ implies $w/a\le w+(1-a)c=E U$; if $a=0$ there is no conditional answered-error statistic. This is not a statement that more information worsens optimized gross risk.
* For attainment, symmetrizing non-leading coordinates leaves the required terminal mean at each error; mixing with a uniform permutation can only move that mean to a less concentrated prior. When the entropy constraint is slack the endpoint is $W_{\max}$. On the refused group, a mixture between a fixed filling vector and its uniform permutation has a genuinely refused prior for every positive mixing coefficient; its entropy fills the open-at-zero interval by continuity. This avoids falsely asserting an attainable jump at $s=0$. The positive-information optimum uses answer-on-tie. I find no conflict with the fixed-initial-experiment formulas or the different tie convention of DR6.
* For the binary example at $a_0=1/2,c=1/4$, reading through crossover $1/5$ on the fair half gives information in $(.096372,.096373)$ nats. Gross Bayes improvement is $1/40$ but both answered-error measures rise to $1/10$ from zero; a fee of $1/20$ is profitable in one numerical scale and harmful in the other. This is a new posterior example, not a reinterpretation of the B73 world labels.

## 4. Reference-law tests and blind composition

**BK1–BK4.** The fixed-tree exponential tilt leaves the starting target weights unchanged. The address is selected once per history, not once per latent state. Cylinder kernels can be glued at a fixed tree and extended by the original conditional law on unrevealed coordinates. History-dependent references here are conditionals of the stipulated full reference (or consistent along a fixed tree), not arbitrary mutually incompatible order-dependent specifications. The frozen denominator in a log report must remain the starting prior; leaf zero probabilities give a supremum under positivity. The fixed-marginal dual remains valid at zero TC by separation and letting a zero multiplier approach from above. For the forced-read minimax lower direction the finite-subcover argument uses continuous fixed payoffs on the compact law class. Restricting the number of trees before allowing that finite subcover would not be justified. Null states must be omitted before evaluating log ratios.

The unread discrepancy in BK3 is not just conditional TC: it also contains changes of the unread marginal rows. On a stopping cut only its **expectation plus prefix charges** is the initial KL. A small root discrepancy does not bound every realized node. The rare-event bound correctly uses the reference cylinder probability and the actual conditional posterior. In BK4 the frozen output law can be used even though it is not the true predictive mixture at a later history: the surplus KL equals the actual output mixture divergence to that frozen law. The expected row score under a hidden state is bounded by the top available distinct-address sum along each path, not by a sum optimized anew under a changed posterior at each comparison.

**Paid decision and drift.** BK6 charges the forced first address exactly before bounding later gain and using the remaining discrepancy. A nonpositive optional upper endpoint implies STOP, not necessarily a strictly harmful first purchase. BK7's predictable score uses the actual expected number of fresh visits after compensation. Reuse does not add a second independent increment. Data-dependent replay flags must be paid for: if $p_i=1-e^{-\theta_i h_i}$ and $q_i=1-e^{-\theta_i}$, then $p_i/q_i\ge h_i$ and $d(p_i\Vert q_i)\le(1-p_i/q_i)\theta_i$ for positive prices by convexity. Conditioning the word on flags for free would be wrong. The two orientations subtract twice the conditional joint entropy in BK7b, leaving precisely the stated slack upper bound. The specialization is a drift cut of one potential, not an assertion that a log-optimal acquisition tree minimizes archive rate.

**Blind lifts.** In BL1a the mass ratio $qw_j/n_j$ is for the **unconditional** observation law relative to the uniform product; the target-conditional ratio would additionally involve $x_t^j/p_t$. Independent singleton ports in the sense of each port being independent of the target do not force constant conditional terminal gain. The strong $(T,J)$ condition gives all-or-nothing pricing in BL1, whereas BK8 legitimately permits branch activation. BL2's exact rationality obstruction needs unique barycentric weights or the extra tag independence. BL3 at exact budget and interior information uses rational weights, not rational posterior coordinates. Its contraction after averaging preserves the barycenter and the convex domain. BL4's strict/nonattained lower gain is enough for strict pointwise continuation but not for a uniform positive margin. At maximum information BL5 uses the specified domain, not a claim about every finite-diameter polytope. In the rank argument, solving at constant rank for a differentiable right null vector and then testing its derivative against the fixed left null vector is valid; neither null vector needs to be a probability vector away from the given point. BL6's linear estimate uses conditional information of a pair averaged over the remaining ports, not a uniform per-slice KL bound.

## 5. Independent finite checks and precision notes

I used a standard-library, assertion-enabled, in-memory rational calculation, no optimization. For each log argument $x>1$, use $y=(x-1)/(x+1)$, sum $2\sum_{i=0}^{243} y^{2i+1}/(2i+1)$ and add at most $2y^{489}/[489(1-y^2)]$ to the upper endpoint; invert smaller arguments with sign reversal. The resulting open intervals are:

| Crossover | $g$ | $u$ | $2u$ | $g+u$ |
|---|---|---|---|---|
| $1/4$ | $(.1308,.1309)$ | $(.0992,.0993)$ | $(.1984,.1985)$ | $(.2300,.2301)$ |
| $1/16$ | $(.4593,.4594)$ | $(.1274,.1275)$ | $(.2549,.2550)$ | $(.5868,.5869)$ |

Enumerating the hidden bit and both flips, then the four binary second-read rules after a fixed first address, gives exactly error $q$ and second-read probability the number of continuing replies divided by two. The BL4 four-symbol membership matrix with weights $(1,1,1,2)/5$ has row and column mark probability $2/5$. These are finite consistency checks, not proofs by extrapolation. The production replay also includes [transfer](../repro/check_transfer.py), [Bellman](../repro/check_bellman.py) and [blind](../repro/check_blind.py) certificates.

The main precision points reported for consideration are the distinction between an optimal and an arbitrary profitable witness, testing all possible histories versus just the current one, and naming the unconditional distribution in BL1a. None changes the acceptance of the scoped results in the reviewed text.
