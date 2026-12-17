# Q12: one pooled pair audit can certify simultaneous preservation, but only with a justified collateral scope

A relevant edit can make the designated fact change correctly while spoiling other confirmed facts. Per-fact or pairwise-average reliability does not give the probability that **every unaffected fact survived on the same record**. For symmetric binary transition summaries, we give the exact interval that *all* the pairwise tables allow. One extra observable, different from the success event itself, closes that interval when at most two collateral facts can fail: on each matched record draw one uniform pair of unaffected facts and record whether the designated fact passed and **both sampled facts failed**. Even with no such cap this gives a sharper, exact moment interval under the stated symmetry. An unweighted pooled audit with unequal pair sampling cannot generically substitute for the uniform pair.

## 1. Contract and scope

Use three arms of one legally matched record: untouched F, relevant-window replacement R and same-kind independently certified irrelevant edit S. Truth and the set of unaffected facts are fixed by the independent fixture before any outputs, not by seeing which answers the reader changed. The edited truth differs for the designated fact only; its sham truth is unchanged. For any collateral fact the externally certified truth is unchanged in all three arms. Let `A=1` when the designated fact is correct at all three arms, hence changes in the correct direction in R and is preserved in S. Put `B_i=1` when unaffected fact i fails to preserve its verified correct answer across all three arms, and `D=Σ_i B_i` for m such facts. An abstention/missing or invalid reply is not a verified correct answer, and an invariant wrong label is not counted as safe. Logical sameness of unchanged truth is not claimed as invariance of the reader.

The target is `J=P(A=1,D=0)`. If `p=P(A=1)>0`, conditional simultaneous preservation is J/p; if p=0 it is undefined, not perfect. Any coupling is the declared same-record/backend-seed/reinitialization protocol, not a claim about cross-world responses under unspecified randomness. Marginal probabilities from separately chosen parents cannot replace same-record pairwise summaries.

The **closed-form sharp theorem** below concerns the binary projected pairwise tables, with symmetric collateral summaries: all similarly labeled unaffected pairs have the same binary table, and each anchor–collateral pair has the same binary table. Assuming exchangeability of the actual reader is unnecessary; averaging any compatible law over collateral permutations preserves these invariant tables and J. If each fact has only two registered full signed response templates (one per flag), the *actual complete signed pairwise tables* are equivalent to the binary ones by recoding; endpoint witnesses then respect those full tables exactly. With richer signed transition alphabets, the closed form is a valid bound on the projection, but generally need not be sharp for the richer saved data. A signed histogram program for the fully symmetric richer case is given below. Asymmetric binary tables can also tighten this bound; the closed form never silently ignores data and then claims full-data sharpness.

This extends rather than repeats the old [Q12 matched replay](https://github.com/20171806011/EM-FloatFormer/blob/63be552afa9167e13f2d53c1db2da21ebdecdbf1/research/dec10_q12_balanced_replay/THEORY.md): its one fact needed its own three-way arm coupling, and its parity witness was across arms. Here each fact's complete signed arm transition is already known as a category; the missing dependence is **across affected and unaffected facts** and the result constructs the optimal intervals and an extra audit. [Q9's partial truth](https://github.com/20171806011/EM-FloatFormer/tree/c695f1e26fee6f704cbb9467e6f150a232149997/research/q9_partial_truth_certificates) and [ternary refinement](https://github.com/20171806011/EM-FloatFormer/tree/1e050b1acfaf20c7e740205771ec3dd85f180fff/research/q9_ternary_rank_moments) use ordered candidate cutpoints, not a collateral count. [Q12 equal-width controls](https://github.com/20171806011/EM-FloatFormer/blob/026ba83d33f4b7262a7b46407bb574be6f1da158/research/q12_equal_width_kernel/README.md) address interventions across windows; the [Q12/Q13 release gate](https://github.com/20171806011/EM-FloatFormer/commit/7aade8e8b3adccfe2e1dfc23f2436b83f0cd2c26) compares fully keyed outputs when available. No archived radio outputs or deployed model were rescored here.

## 2. The sharp pairwise interval

The retained binary tables give

    p = P(A=1)
    s = E[A D]      = Σ_i P(A=1,B_i=1)
    s0 = E[(1−A)D]  = Σ_i P(A=0,B_i=1)
    R = E[binom(D,2)] = Σ_{i<j} P(B_i=B_j=1).

Under symmetry they are also sufficient to reconstruct *all* the retained binary tables: each single collateral probability is (s+s0)/m, each anchor–collateral intersection is s/m, and each collateral joint failure is R/binom(m,2). Treat them as exact population quantities. For m=0, J=p; for m=1, J=p−s from its pairwise table. Assume m≥2 below.

Let q=E[A binom(D,2)], which is not generally given. For a group of probability u and first moment v, define its feasible second factorial-moment interval

    L(u,v) = k v − u k(k+1)/2, with k=floor(v/u), if u>0
    U(v)   = (m−1)v/2.

For a group of zero mass use L(0,0)=U(0)=0. For compatible tables, feasible q fill exactly

    q_L = max{ L(p,s),   R−U(s0) }
    q_U = min{ U(s),     R−L(1−p,s0) }.                      (1)

To see this, fix D∈{0,…,m}. The lower chord through k and k+1 is valid on the integer support because `(D−k)(D−k−1)≥0`. A mixture with its mean at v/u on these two adjacent integers attains the lower bound (for mean m use only m). The line through 0 and m gives the upper bound and is achieved using those endpoints. Mixtures of the two laws attain all intermediate moments. Since the A and A=0 groups can be chosen independently subject only to q+(R−q)=R, their intersection gives (1).

For **fixed q**, if s=0 then J=p. Otherwise put

    μ = 1+2q/s,        k = min(m−1, floor μ)
    g_lo(q) = (2ks−2q)/(k(k+1)),
    g_hi(q) = s−2q/m.

The exact interval at that q is

    p−min(p,g_hi(q)) ≤ J ≤ p−g_lo(q).                       (2)

Proof with witnesses: let g=P(A=1,D≥1). On the integers 1,…,m form the size-biased probability with mass d P(A=1,D=d)/s. Its mean is μ, and g/s is its mean of 1/d. The chord through k,k+1 is a global lower bound on this discrete support because the difference is `(d−k)(d−k−1)/(d k(k+1))`. The chord through 1,m is a global upper bound by `(d−1)(m−d)/(m d)≥0`. The adjacent two-point law at mean μ and the endpoint two-point law at mean μ attain them, including boundary degenerate laws. Undo size bias by multiplying each mass at d by s/d and put the remainder of p at D=0. If the upper extremizer would use more than p mass on positive D, mix the two size-biased laws with common mean μ until its positive mass is p. Compatibility ensures the lower extremizer already fits within p. This gives every g in [g_lo,min(p,g_hi)], and hence (2).

Finally, `g_lo(q)=max_{j=1,…,m−1}(2 j s−2q)/(j(j+1))` by the same adjacent-chord proof. Both g bounds are nonincreasing in q. The sharp endpoints from **pairwise tables alone** are therefore

    [ p−min(p,g_hi(q_L)),  p−g_lo(q_U) ].                  (3)

For each constructed law of (A,D), choose a size-D subset of collateral facts uniformly conditional on each (A,D). The resulting binary pairwise laws verify all recorded symmetric tables above, and the separate A=0 group may use any law attaining the matching moments allowed by (1). Convex mixtures of endpoint laws fill the whole interval. Under the two-template condition this construction lifts to the exact recorded signed pairwise laws. These are distribution-level sharp statements. At a fixed finite tape size, integer divisibility of individual atoms can further restrict which endpoints are attainable; rational examples can be embedded at a large enough common tape length.

## 3. Which one extra joint observation to save

On each matched record, sample a **uniform unordered distinct pair** I,J of unaffected facts independently of the episode. Audit just whether A=1 and B_I=B_J=1 on that record, using the same registered three-arm evaluation. This does not require retaining or evaluating all m signed transitions on each joint-audit record. It yields a pooled population hit probability

    t_pair = P(A=1, B_I=B_J=1) = q / binom(m,2).

The marginal and anchor–collateral data needed to obtain p and s must already be separately available. One observed hit bit is not an exact probability. On a finite sample report sampling uncertainty in t_pair, propagate it through q and the interval, and respect independently sampled parent/context groups rather than counting repeated edits as independent evidence.

If there is an **external registered reason** that D≤2 on A=1, then pointwise `1{D=0}=1−D+binom(D,2)` on that support. Thus

    J = p−s+binom(m,2) t_pair.                             (4)

This identity with a uniform pair requires **no exchangeability**, no independence between collateral errors and no assumption about A=0. The cap is not inferred from low pairwise losses. Without it, use (2) on compatible moments; with richer/asymmetric summaries further tighten via the complete finite constraints. If the point is to certify an unobserved safety event, directly logging that event would require assessing *all* collateral facts on each sampled record. Formula (4) instead uses a three-fact audited conjunction per record: one designated fact and two others.

**Why uniform is necessary for the unweighted pooled-bit design.** Suppose pair i,j is queried with fixed weight w_{ij}; identity of the selected pair is then discarded and only the unweighted hit rate pooled over episodes is retained. Let e,f be two pairs with different weights. For e={i,j}, define a signed perturbation of the damage-subset mass `V_e=δ_e−δ_{\{i\}}−δ_{\{j\}}+δ_empty`; it preserves mass and each collateral single and changes just pair e by one. For f use its analogous pulse. In the A=1 stratum add `η(w_f V_e−w_e V_f)` with η>0 sufficiently small, and in A=0 subtract the same quantity. Start with full support on the empty set, all singletons and all pairs in both strata to keep both distributions nonnegative. All released pairwise tables stay fixed: anchor–collateral tables by the preserved singles; collateral pairwise tables by cancellation across A. The extra weighted pooled hit also stays fixed, but J shifts by `η(w_f−w_e)≠0`. Both populations obey D≤2 and can use exactly the two signed templates per fact. Thus no unequal unweighted design identifies J for all populations in that class. If each pair identity is logged, an inverse-probability-weighted statistic can instead estimate q when support is complete; that is a different observation contract. Under exact collateral exchangeability, each individual pair has the same hit rate, so uniform is not necessary on that narrower class.

## 4. Two examples with actual signed pairwise embeddings

Per fact, use a distinct, fixed original truth bit b if desired. For the designated fact the two registered reply triples are `(0,1,0)` (A=1) and `(0,0,0)` (A=0). For collateral fact i the two triple templates are `(b_i,b_i,b_i)` (B_i=0) and `(b_i,1−b_i,b_i)` (B_i=1). True arm labels for it stay b_i regardless of replies. Choose the damaged subset uniformly at the specified cardinality. Equality of the binary tables then implies equality of every raw three-arm signed transition table pair; the fixtures are response countermodels, not real radio readers.

- **Three unaffected facts, cap proven.** World L: `(A,D)=(1,1):1/2,(0,0):1/4,(0,2):1/4`. World U: reverse A in those rows. Both have `p=s=s0=1/2,R=1/4`. The same full signed pair tables allow the sharp interval [0,1/4]. The new pooled hit rate is 0 in L and 1/12 in U. Equation (4) gives the exact J in either world using only the pooled triple audit; conditional safe rates are 0 and 1/2.
- **Five unaffected facts, cap not available.** Hold A=0,D=0 at mass 1/2 in both worlds. In L, A=1 has D=1 at mass 1/3 and D=4 at 1/6. In U, A=1 has D=0 at 1/6 and D=3 at 1/3. Both have `p=1/2,s=1,s0=0,R=q=1`, identical raw full signed pairs and identical pooled hit 1/10. The sharp interval is [0,1/6], attained by these two worlds, not the spurious point estimate 1/2 from treating the cap as observed. Conditional simultaneous safe rates range from 0 to 1/3.

## 5. Richer signed data: retain rather than collapse

When the *full signed* collateral pair tables are invariant under collateral relabeling (after canonicalizing each fact's truth orientation), one can get the exact full-data interval without enumerating labeled complete vectors. Use a nonnegative variable x_{a,n} per designated signed category a and per unsigned **histogram** n=(n_c) of collateral signed-category counts with sum m. Impose normalization and the actual saved tables:

    P(anchor=a)                = Σ_n x_{a,n}
    P(anchor=a, coll=c)        = Σ_n x_{a,n} n_c/m
    P(coll_1=c, coll_2=d)      = Σ_{a,n} x_{a,n} n_c(n_d−1{c=d})/[m(m−1)].

Minimize and maximize `Σ x_{a,n}` over a passing designated category and histograms supported only on correct-preservation categories. If uniform-pair pooled hits were saved, imposing them adds its known linear functional with bad-category count Σ_bad n_c. Necessity follows by symmetrizing the joint distribution without changing symmetric evidence or the score. Sufficiency follows by allocating each x uniformly among all labeled vectors with that histogram. Thus this program is exact for the richer invariant signed tables, unlike indiscriminately applying (3) as if category detail were absent. Without symmetry a generic exact program can use full labeled vectors; no cheaper universal rule is asserted.

## Reproduce and limits

Run `bash reproduce.sh` from this directory with Lean 4.36 and matching mathlib on `LEAN_PATH`. The Lean declarations check the integer factorial and reciprocal supporting chords, endpoint/adjacent attainability equations, size-bias mean/positive mass finite sums, clipping interpolation, capped-two identity and weighted null algebra. The full protocol semantics, exact probability laws, histogram formulation and continuous optimization assembly are written mathematics; not claimed as an end-to-end Lean theorem. The Python standard-library audit independently enumerates rational LP bases for binary sizes 2 through 5, and checks the complete signed pair tables and pooled scores for the explicit fixtures. No existing recordings, model calls, public-data fetches beyond inspecting pinned project references, or paid compute.
