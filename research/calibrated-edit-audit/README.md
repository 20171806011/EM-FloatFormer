# Who benefits from a revision? Exact audits with partially paired truth

Two successive binary forecasts can both be exactly calibrated and **90% correct on the same cases**, yet an upward change that is beneficial for 8 of 10 cases in one compatible batch is harmful for 8 of 10 in another. We assume even the *joint* old/new score histogram is known. The missing information is the placement of external truth inside that histogram. A bridge/cycle calculation gives an exact audit budget when abstentions are allowed; bounds from already partially labeled cells can certify verdicts even without a full audit. This is a finite-batch, worst-case statement. It does not measure RF or LLM performance.

## A minimal score-pair example with a sharp audit consequence

Every cell in the following two-by-two block has ten cases; entries are **numbers of true positives**, not predictions. Row and column bins both carry the two scores 0.4 and 0.6. Add 60 cases at score pair (0,0), all negative, and 60 at (1,1), all positive.

| old score / new score | 0.4 | 0.6 |
|---|---:|---:|
| 0.4 | 8−k | k |
| 0.6 | k | 12−k |

These are exactly all compatible positive-count tables, for every integer **2 ≤ k ≤ 8**. Row/column totals are 8 and 12 positives per 20 cases so both forecasts are separately calibrated *conditional on their own score*. Threshold at 0.5: both are correct on 144/160, regardless of k. On the upward cell the net change in number correct is 2k−10; on the downward cell it is 10−2k. In particular the two edits always have zero total net gain, while the two individual minimum gains add to −12, an unattainable simultaneous outcome. A retrospective critic with only the previously stated histograms and marginal calibration cannot say **which** group benefited. An audit with six known external positives in the upward cell and no known negatives narrows the common k to [6,8]; it certifies positive net gain upward and negative net gain downward without labeling a single downward case. It still cannot identify exactly which unaudited individuals benefited.

These are separately calibrated scores, **not** an assertion that the new probability is an ideal posterior for an information set containing both scores. Under that stronger assumption the event probability conditional on the score pair equals the new score (tower property). Interpreting separate calibration as a nested Bayes guarantee would discard the counterexample by adding a hypothesis.

## Exact intervals from arbitrary paired audits

Take the bipartite multistratum support graph G, with one edge per observed old/new score-bin pair (a simple bipartite graph in this setup). Record counts m_e and both one-way true-positive totals are known exactly on the *same immutable binary target* and case pool. Write x_e for unknown positives, l_e ≤ x_e ≤ u_e. Without labels the box is [0,m_e]; verifying p_e individual positives and n_e individual negatives gives [p_e,m_e−n_e]. A complete cell count is an equality, not one individual observation. Remove already fixed edges after subtracting them from their incident sums. Missing bins are absent, not fictitious zeros feeding a forecast. If exact margins, labels and boxes are inconsistent, flag an infeasible audit rather than computing gains.

Feasibility is a capacitated integer transportation problem. Subtract lower bounds, connect source to row margins and column margins to sink, and use capacities u_e−l_e on row→column edges. Check nonnegative residual margins, equal total, and full saturation. Integer data admit an integral maximum flow. Select **any** feasible table x. To compute the sharp range on edge e = i→j, remove both directions of e and make the residual directed graph on all other edges: forward capacity u_f−x_f, backward x_f−l_f. Let H(a,b) be maximum flow from a to b in that graph. Then

    min x_e = x_e − min(x_e−l_e, H(i,j))
    max x_e = x_e + min(u_e−x_e, H(j,i)).

Indeed, a feasible change increasing e by k must send k back from j to i through the other edges, modulo irrelevant circulations. Conversely, a residual return flow plus e makes a feasible circulation. Truncating integer augmenting paths realizes **every integer** between the endpoints. Decreases are symmetric. No rounding of a real probability relaxation is needed. This accounts for global bottlenecks rather than treating cells as independent Fréchet boxes.

In a disagreement stratum an upward edit gains 2x_e−m_e correct answers, a downward edit m_e−2x_e. Transform the interval through the appropriate signed affine function. Certify a positive or negative stratum only if all feasible tables agree on that sign; a singleton zero is a genuine tie; otherwise abstain. Sharp worst-case net gain on a *prespecified collection* of edits is its linear objective minimized over **one** shared transportation table (min-cost flow); summing individual worst-case endpoints need not be sharp, as above. None of these signs guarantee per-person correctness or familywise coverage on a future sample.

## Exact cost of investigating some strata and abstaining elsewhere

The unit in this theorem is **one complete cell truth count** uniformly priced, even if it costs many individual labels to obtain. The allowed query cells are all unknown edges. F is any prespecified subset of disagreement edges. Each output is a per-cell count (or, in the sign version, strictly helps/ties/hurts); at most s other focal cells may be left unresolved. Write β(H)=|E(H)|−|V(H)|+c(H) for the cycle rank, including isolates in c. For a specified retained target subset T⊆F put

    k(T) = β(G) − β(G without edges T)
    K_s = min { k(T) : T⊆F and |F minus T|≤s }.

**Upper bound** K_s complete-cell audits suffice nonadaptively for every feasible batch. For **counts** K_s is also a worst-case lower bound if the fixed-margin problem admits a single feasible integer table with at least one unit of slack in both directions on every still-unknown edge. For **signs** the same exact equality holds when one such table is also centered at x_e=m_e/2 on all e∈F. This condition needs even m_e there. On arbitrary uncentered or boundary-only data the upper bound remains valid, but the lower bound need not: an entire ambiguous count interval can lie on the same side of the half threshold. Counting ties separately matters to the stated three-valued output; the two perturbations below also prevent a uniform nonnegative-or-negative classification at a centered unresolved target.

*Upper proof.* Build a spanning forest in G without T, then extend it greedily using edges of T. Query just those target edges that would close a cycle. There are k(T) such edges; the rest form a forest on the contracted nontarget components. In the resulting unqueried graph, no target lies on any undirected cycle. Subtract any two feasible tables with the same query transcript and orient all edges from rows to columns. This difference is a circulation, and on a bridge a cut balance forces it to be zero. Thus all of T are identified. The possibly unqueried nontarget cycles need not be resolved.

*Adaptive lower proof.* Answer successive audits with the values of the single interior table x*. At the resulting leaf let A be the queried edges and T the focal cells the policy claims to certify. Any unqueried cycle containing a cell of T supplies a signed alternating unit perturbation: both x*+d and x*−d retain all margins, boxes and audit answers, hence reach the same leaf. They disagree on that count, and in the centered case they give opposite net-gain signs. Thus every cycle in G without A avoids T. Its cycle space embeds into that of G without T, so β(G without A)≤β(G without T). Removing one edge lowers cycle rank by at most one. Therefore |A|≥k(T)≥K_s regardless of how the branch chose audits or abstentions. The upper procedure does not assume adaptivity and can query target cells only. For weighted abstention costs replace the admissible subsets in the minimum by a weighted coverage constraint; this is an exact characterization, not a claim of a polynomial algorithm for selecting the best T. It is a bound for zero-error worst case, not expected queries under a prior.

The centered model does not require all published scores to be tied at 0.5: one can add known positives/negatives in fixed cells, changing the margins outside the unknown graph. The above numerical witness has k=5 interior and both disagreements centered; the exact complete-cell budgets for certifying zero, one or both focal verdicts are respectively 0, 1 and 1. Once one verdict is established this way, the other costs nothing extra. When partial labels already exclude the center, both can instead be certified with *zero further* audits.

## Scope, precedents, and reproduction

Classical work already relates suppressed-cell invariants to graph cycles: [Kao and Gusfield, linear invariant test](https://doi.org/10.1137/0406037); review this before claiming originality. The integral flow argument uses the standard [Ford–Fulkerson max-flow method](https://doi.org/10.4153/CJM-1956-045-5). For calibration versus information-conditioned ideal forecasts, see [Gneiting and Ranjan, prediction spaces](https://arxiv.org/abs/1106.1638). The contribution here is the explicit revision-direction example and protocol: conditional gain intervals after partial truth audits, plus the sharp target/abstention budget against adaptive complete-cell inspection under the stated slack/centering conditions. We do not claim a new network-flow algorithm or priority for the graph invariant. The project's [Q12/Q13 release gate](https://github.com/20171806011/EM-FloatFormer/commit/7aade8e8b3adccfe2e1dfc23f2436b83f0cd2c26) distinguishes external truth from detector self-consistency; this result is for actually verified external totals. Its cohort conclusions do not substitute for independent per-record RF validation.

    python3 -B replay.py | diff - EXACT.json
    sha256sum -c SHA256SUMS
    # Lean 4.36.0, mathlib4 fc4f59e577feb1a4956671bc04ac18aaaf8cd842
    lake env lean -DwarningAsError=true --trust=0 -o EditAudit.olean EditAudit.lean | diff - LEAN.txt
    # With mathlib and its dependencies on LEAN_PATH:
    LEAN_PATH="$PWD:$LEAN_PATH" leanchecker EditAudit

The CPU oracle independently enumerates 425 margin classes of two-by-three integer tables with capacities two, checks every reachable integer in 24,870 cell interval tests (including partial labels), and exhaustively optimizes actual adaptive query trees versus the proposed formula for all focal subsets/abstention allowances on all 64 subgraphs of K(2,3), 2,187 comparisons. These small graph checks are algebraic, not measured calibration bins. Lean checks 12 declarations: invariance of balances/transcripts under invisible shifts, two-sided slack, opposite centered gains, scalar rank budgeting, the complete concrete table fiber, sharp partial-label consequences, both accuracies, and opposite stratum gains. The graph cycle-space characterization, adaptive decision-tree embedding, path integrality construction and general abstention theorem have **written proofs**, not end-to-end Lean formalizations. No RF records, training, hardware or energy measurements.
