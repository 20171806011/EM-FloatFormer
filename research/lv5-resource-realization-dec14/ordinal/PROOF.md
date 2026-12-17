# Stable decisions are not stable evidence

## 1. Scope and score scale

Fix a finite family of cells \(c\). A cell specifies a target binary proposition, a sealed observation label, and a known testing context (such as wording or nuisance regime). Its Bernoulli posterior \(p_c\) is the ground truth for a **probability report**, not the realized 0/1 outcome. Let \(r_c\in\mathbb R\) be a frozen scalar readout obtained before any calibration. Fix allowed context-pair contrasts \(E\) and tolerances \(\eta_{cc'}\). An edge in \(E\) is a *semantic claim or experimental specification* that the score should remain the same, or within the stated tolerance; it does not assume that the correct probabilities really agree. Cells in one contrast do not have to have the same sealed label, and equivalent wordings need not have identical raw scores. Roles and assays are included in the same set of cells.

The deployed map \(h\) is **one shared**, deterministic monotone calibrator: it sees just the scalar \(r_c\), not the wording, nuisance, or role. It returns \(u_c=h(r_c)\) in a declared bounded interval. If desired fix slopes \(0\le\ell\le L<\infty\) between consecutive distinct observed scores on the frozen raw scale. The calibrator can be piecewise linear between these points and extended constantly outside the observed interval. A positive lower slope applies only within that interval; it is deliberately stronger than nondecrease. Without bounds on variation, take \(\ell=0,L=+\infty\). Costs of changed readout or context-specific calibrators are not zero: access to a context tag, or storing a separate fitted map per tag, belongs to a different protocol.

Two choices of reporting scale are important.

* When the objective is calibrated **absolute probability**, use \(u\) as the probability scale (take bounds strictly inside \((0,1)\) if needed). A Brier excess \(\varepsilon\) at posterior \(p\) is exactly \((u-p)^2\le\varepsilon\). Optional constraints keeping each score on the same side of a fixed decision threshold, with a fixed margin, also just give intervals.
* When target base rates differ in known contexts but it is **evidence** that should remain the same, use prior-corrected log odds: \(u\) is log evidence, predicted probability \(\sigma(u+\operatorname{logit}\pi_c)\). The true evidence on a positive-support cell is
  \[
     e_c=\operatorname{logit} p_c-\operatorname{logit}\pi_c
         =\log \frac{\Pr_c(S=s_c\mid Y=1)}{\Pr_c(S=s_c\mid Y=0)}.
  \]
  Equality of the likelihood ratios is the physical condition for invariant calibrated evidence on that edge (equivalently multiply the corresponding likelihood numerators and denominators crosswise). If one instead asks for invariant absolute calibrated probabilities, the actual condition is equality of the likelihood ratios *times the prior odds*. Prior stability must not be smuggled into an invariance claim.

For binary Brier and log loss, or another specified scoring divergence whose sublevel set in the report is a closed interval in the allowed score range, the requirement of per-cell excess at most \(\varepsilon\) yields an interval \([a_c,b_c]\) of allowable calibrator outputs. For log loss its endpoints solve the binary KL bounds; inverse sigmoid with the stated prior shift preserves intervals. We do not assume every unspecified nonconvex score objective has this property. Unique strict score propriety means zero excess specifies exactly the correct report. Full Bayes-rate decisions at one cost threshold do **not** have such uniqueness.

## 2. Exact compatibility theorem

Index the distinct observed raw score values in ascending order \(s_1,\ldots,s_N\). Set \(u_j=h(s_j)\). All cells at the same raw level share one unknown; intersect their allowable intervals, including hard range and sign constraints. Denote resulting endpoints by \(a_j,b_j\). An empty intersection fails.

Build a directed weighted graph; an arc \(j\to k\) of weight \(w\) means \(u_k-u_j\le w\).

* Consecutive scores give arcs \(j+1\to j\) of weight \(-\ell(s_{j+1}-s_j)\), and \(j\to j+1\) of weight \(L(s_{j+1}-s_j)\) if finite.
* Each nuisance/wording edge contributes both directed arcs of weight \(\eta_{cc'}\), at the raw score levels of its endpoints. Exact equality uses weight 0. We can also encode separate directional tolerances.
* Let \(D(j,k)\) be directed shortest-path cost; if unreachable set \(D(j,k)=+\infty\). Without negative cycles \(D(j,j)=0\).

**Theorem.** One common bounded calibrator exists **if and only if** there is no negative directed cycle and
\[
       a_k-b_j\le D(j,k)\qquad\text{for every reachable }j,k .
       \tag{1}
\]
All operations depend only on the experiment, comparisons, and the allowed scale, not on trying out candidate decoder circuits. In particular it covers equality classes linked by intervening ordinal constraints, not just separate wordings or isolated pairs.

Necessity: sum arc inequalities along any path; along a negative cycle this gives \(0<0\). Apply the interval endpoints to the shortest-path inequality. Sufficiency: use
\[
     u_k=\min_{j:D(j,k)<\infty}\{b_j+D(j,k)\}.
     \tag{2}
\]
The term \(j=k\) bounds it above by \(b_k\), and (1) bounds every term below by \(a_k\). For any arc \(k\to v\), carry the minimizing source for \(k\) along that arc; this proves \(u_v\le u_k+w\). Thus linear interpolation on the frozen raw knots satisfies all slope constraints. Evaluation requires one fixed table with at most \(N\) knots and no context access. Signed shortest paths, checking endpoints and reconstructing the table are polynomial in the explicit cell graph. Negative cycles or violated endpoint inequalities provide certificates without a fitted model.

For illustration, at bare uniform distance tolerance \(\delta\) around required readings \(v_c\) in an unclipped scale, apply the pairwise test before intersecting the ties. If there are no negative cycles:
\[
 \delta_*=\frac12\max\Big\{0,\ 
     \max_{\substack{c,c'\\D(i(c),i(c'))<\infty}}
       v_{c'}-v_c-D(i(c),i(c'))\Big\}.
 \tag{3}
\]
Here \(i(c)\) is the raw knot of \(c\). When the desired scale is probability and the constructed values stay in the declared range, minimax excess Brier is \(\delta_*^2\). With clipping, endpoint intersections in (1) are the authoritative formula; one must not silently use (3) outside its stated range. For log-loss risk, increasing \(\varepsilon\) expands the cell intervals, so the same test gives the minimax boundary by scalar search. If \(\varepsilon=0\), the necessary comparisons reduce to simultaneous equalities on the imposed contrast graph and correct global ordering, including raw ties.

**Discrete score storage.** In the important case of monotonicity and exact equality only, collapse the forced-equality blocks first. An invariant pair forces all intervening raw knots to have the same output; overlapping blocks propagate. Remaining blocks form a chain. Given their allowable intervals \([a_j,b_j]\), define \(A_j=\max_{i\le j}a_i\), \(B_j=\min_{i\ge j}b_i\). They are nondecreasing envelopes, and \(A_j\le B_j\) for all \(j\) is feasibility without a discrete budget. A common constant on consecutive blocks \(j,\ldots,k\) is feasible iff \(A_k\le B_j\). Greedily take the longest feasible run and record its value \(A_k\), then advance. These recorded values are nondecreasing. Any feasible assignment with \(K\) distinct levels has \(K\) consecutive runs; extending the first to the longest feasible end only deletes an initial portion of the rest, and cannot increase the required number of subsequent runs. Induction proves that the greedy algorithm minimizes the number of retained levels. This last criterion is *not* asserted under nonzero lower slopes or general two-sided distance constraints.

## 3. A word-shift obstruction with an exact tolerance frontier

Choose \(n\ge2\) equiprobable positive-decision confidence cells with correct probabilities \(p_j=5/8+(j-1)g\), \(g=1/[4(n-1)]\). Add equally weighted mirrors \(1-p_j\) on negative cells to make the prior exactly \(1/2\). The construction is a proper finite experiment: draw the cell uniformly, then draw its Bernoulli truth. Reveal one of two wordings independently; hold the cell and truth fixed under wording switches. The same unchanging sealed label is available. There is no real change in Bayes confidence between equivalent wordings.

For the positive cells, use raw scores \(r(A_j)=2j-1\), \(r(B_j)=2j+2\) under wordings A and B. Mirror the scores for negative cells. Both wording-specific rankings are strictly correct, and the sign decisions are right in the Bayes sense under all wording contrasts (not zero realized error). The largest unconstrained decrement along any increasing pair of raw scores is just one step \(g\). Each equivalence links \(A_j,B_j\); interleaving causes a chain. Let the tolerated output difference on each wording pair be \(\eta\ge0\). On the probability scale, with a single shared monotone calibrator, the sharp maximum-error frontier is
\[
       \boxed{\ \delta_*(n,\eta)=\tfrac12\max\{g,\ 1/4-(n-2)\eta\}\ }. \tag{4}
\]
Even adding Lipschitz bound \(L=1\), hard range \([1/16,15/16]\), and a sign margin \(1/16\) for this ladder leaves (4) unchanged.

For the lower bound, \(r(A_{j+1})<r(B_j)\), giving \(p_{j+1}-\delta\le h(A_{j+1})\le h(B_j)\le p_j+\delta\). Moreover \(h(A_{j+1})\le h(A_j)+\eta\); start from \(h(A_2)\le h(B_1)\) and telescope through the later A-blocks. Together \(p_n-\delta\le p_1+\delta+(n-2)\eta\). Both bounds hold already on positive cells. For attainability let \(f=\min(g,\eta)\), \(R=1/4\), \(x=p_1+(R-nf)/2\). Assign \(h(A_j)=x+(j-1)f\), \(h(B_j)=x+jf\) for \(j<n\), and \(h(B_n)=h(A_n)\). This obeys their raw order and the tolerance on each pair, with endpoint error \((R-(n-2)f)/2\); errors on the two progressions are linear in \(j\). If the first A value would sit too close to the decision threshold, set it to \(\max(h(A_1),p_1-g/4)\). It is still below \(h(A_2)\), cannot increase error or pair deviation, and gives the asserted sign margin. Mirror the scores for negative cells. The output range is strictly interior; all observed raw gaps are at least one, so the constructed nondecreasing map has observed slopes at most 1.

At exact wording invariance the positive range collapses to one value and the negative range to another. The best uniform probability error is \(1/8\), worst per-cell Brier excess \(1/64\), irrespective of how small \(g\) is. For equal cell weights the best *average* excess Brier is the within-polarity variance, \((n+1)/[192(n-1)]\). This is not a calibration of thresholds or an erroneous wording-dependent prior. The two wording-specific monotone maps separately achieve truthful calibrated scores and invariant outputs; it is the single-map, no-context-access constraint that fails. Hence tiny local order violations do not guarantee small joint calibration loss.

## 4. A stronger nonidentification witness: identical decisions **and** truth paths

Here the obstruction is not a poor scalar scale. Let \(Y\) be fair, \(D=Y\oplus E\), with \(E\) hidden. The independent intervention coupling holds \(Y,D\) fixed when it selects which auxiliary sensor to reveal. Given a prior noise draw use two uniform binary auxiliaries \(U_0,U_1\); the sealed observation under regime \(j\) is \((D,U_j)\). The target flips under \(Y\mapsto1-Y\) at fixed noise, so \(D\) also flips. Consider two worlds:

| World | \(P(E=1\mid U_0=0)\) | \(P(E=1\mid U_0=1)\) | \(U_1\) |
|---|---:|---:|---|
| Null | \(1/4\) | \(1/4\) | Independent fair |
| Informative | \(1/16\) | \(7/16\) | Independent fair |

In both worlds \(Y\) is independent of \((E,U_0,U_1)\). Rates are strictly between zero and \(1/2\). The overall noise is \(1/4\), and Bayes actions choose \(D\) in every cell at the standard threshold. In fact all thresholds strictly between \(7/16\) and \(9/16\) give the **same** full decision path at both interventions and after the target flip. The joint distribution of the true label and those decision paths is identical, including all observed decision correctness. Separately, the marginal joint raw cache path \((D,U_0,U_1)\) is identical, since uniform \(Y\) masks \(E\) in \(D\). The joint law *combining* realized labels with auxiliary observations is **not** identical; no claim that ordinary calibration data are uninformative.

Exact invariance of a probability report under the paired intervention now forces it to be a function of \(D\) alone: given \(D\), all four \((U_0,U_1)\) pairs are possible, connecting every conditional context even if a decoder may read regime and all sealed bytes. In the null this loses nothing. In the informative world for \(D=1\) the posterior of \(Y=1\) is \(15/16\) or \(9/16\) in regime 0 and \(3/4\) in regime 1 (mirror when \(D=0\)). Every invariant report has worst probability error at least \(3/16\), attained by \(3/4\) and its mirror, and the minimum average Brier excess over equally likely regimes is
\[
      \frac12(3/16)^2=\frac{9}{512}.
\]
This follows by averaging the conditional Brier regret; the least-squares constant is the mean. It is also the projection onto the coarsened posterior \(\Pr(Y=1\mid D)\). Append any independent extra roles if desired: the equivalence of all decision/truth paths is preserved under products, and the existing calibration obstruction survives. The example illustrates that the **likelihood mechanism** can change in a nuisance contrast even when task actions do not. In contrast to §3, allowing a separate raw calibrator per wording or regime cannot make both proper accuracy and full counterfactual invariance hold here.

## 5. Identifiable conditions and an actual falsifier

If the permitted Bayes actions are queried at cost thresholds \(T\), then identical decisions at those thresholds mean the two probabilities lie in the same cell of the half-open partition cut by \(T\) (fix the tie convention). With a dense set this identifies the posterior exactly; with finite thresholds the largest cell diameter is the sharp information-only upper bound on the discrepancy. For log odds use the analogous intervals after the known prior normalization; without a probability floor, the endpoint cells can have unbounded log-odds width. Sparsely changing class costs or base priors at one or a few operating points is insufficient. An *observed model* is not automatically an oracle for Bayes decisions at changed costs.

A prospective test, not performed here:

1. Freeze the semantic targets and comparison pairs, admissible scale (and priors if testing likelihood evidence), required invariance tolerance, slope/range constraints, allowed discrepancy, and finite cells before any new labeled outcomes. Include equivalent-wording interventions independent of truth, and separately label physical nuisance manipulations. Freeze the raw readout or its aggregation procedure.
2. Obtain independent new labeled trials within each declared cell, treating matched trials or groups as the dependence unit. Fit calibration on a separate development sample if an actual fitted system is being evaluated. Bound the true probabilities simultaneously by \([L_c,U_c]\) using a method justified by the design; in the simplest independent Bernoulli-row setting use prebudgeted per-cell exact binomial intervals with a union-adjusted failure rate. Convert intervals monotonically if using prior-corrected log odds.
3. For uniform score distortion budget \(\delta\), a predeclared path \(i(c)\to i(c')\) with
   \[
        L_{c'}-U_c>D(i(c),i(c'))+2\delta
   \]
   falsifies the existence of **any** allowed common invariant calibrator at the simultaneous coverage level, not just a particular fitted map. For a desired proper-loss tolerance use the full intervals and condition (1); using pessimistic and optimistic endpoints distinguishes absence of evidence from proven fit/unfit. A physical likelihood-order failure and a wording-only scale-order failure have different interpretations. Report them separately.
4. Absence of a lower-bound witness is not a validation. To robustly certify feasibility on these cells for all posteriors in the simultaneous confidence box, use the opposite endpoint test with \(U_{c'}-L_c\), plus the exact range and decision constraints where applicable. Then fit and evaluate a frozen candidate separately if behavioral calibration is needed. Rows with missing truth, changing target meaning, shifted priors not corrected, or failed coupling cannot support attribution.

**Assumption removed:** Bayes-correct invariant decisions do not pin down invariant confidence, and individually order-preserving wordings need not admit one common scale. **Transferable principle:** calibrator realizability depends on downstream loss intervals and directed path constraints; the likelihood-factorization condition separately governs whether there is any invariant truthful evidence to realize. **Boundary:** finite declared cells and a chosen common scalar class, not a guarantee about learned representations, continuous interpolation beyond tested cells, or empirical model behavior. No field or project holdout data appear here.

