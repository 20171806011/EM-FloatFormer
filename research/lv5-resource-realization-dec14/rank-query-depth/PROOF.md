# Exactly deciding a selected rank with paid eligibility queries

The earlier selected-null envelope (0d0645516c380f934cc7126cb2123559d7482487) tells us when incomplete certification is already enough. This note asks the converse resource question: how many additional eligibility bits are necessary in the worst case to decide on which side of a fixed rank cutoff the actual table lies?

Fix one observed accepted index of weight w0 > 0, known scores and positive weights for every other candidate, and a cutoff 0 < u < 1. Let T be the other indices tied with or above the observed score, L the lower indices and e_j their unknown binary eligibility bits. The rank is

    r = (w0 + sum_T w_j e_j) / (w0 + sum_T w_j e_j + sum_L w_j e_j).

Thus r <= u iff (1-u)(w0 + sum_T w_j e_j) <= u sum_L w_j e_j. Complement the bits in T, preserving what one query can reveal. This is a positive weighted threshold with RHS (1-u)(w0+sum_T w_j), and weights u w_j in L and (1-u)w_j in T. The transformation is a bijection; any certified promise must also be transformed, not forgotten. On the full cube, the current lower and upper possible sums give exact stopping: YES if the lower reaches the threshold, NO if the upper is strictly smaller, and otherwise both labels remain reachable.

## Exact worst case on the full cube

The optimal deterministic worst-case number of unit queries equals the number of relevant bits, where relevant means some assignment of other bits makes it pivotal. The upper bound queries exactly those bits. For the lower bound, consider a restriction preserving full freedom of the unqueried bits. Relevance is upward in the weights: if bit i is pivotal at base sum b excluding i, b < threshold <= b+w_i. If a heavier bit j is absent in that witness, toggling j from the same base suffices. If it was present, clear j and set i, giving base b-w_j+w_i <= b, whose increase by w_j reaches b+w_i. Hence j is pivotal. When the algorithm queries q, and any other relevant bit remains, take a pivotal witness for the smallest-weight *other* relevant bit and fix q as it was in that witness. That bit stays relevant in the restriction; every other previously relevant unqueried bit is at least as heavy and remains relevant. Previously irrelevant bits stay irrelevant under restriction. Induction forces every relevant bit to be queried on a worst-case path; if q is the last remaining relevant bit the query already paid for it. With a finite table, zero-error randomized policies with a hard query cap cannot improve it: take the intersection over inputs of the probability-one correctness-and-cap events and fix a seed. Expected query cost and unequal query prices are not covered.

## A promise restores a strict adaptive gain

Suppose only the observed row is in the tail, its weight is one and the three lower-score rows have equal weights one. At u=1/3 the verdict is at least two eligible alternatives. Suppose the independently certified promise is b<=c (both bits). Query a. If a=0 the answer is b; if a=1 the answer is c. Each branch is nonconstant and two queries suffice. No fixed pair suffices: for the pairs (a,b), (a,c) and (b,c) respectively, admissible same-observation opposite-verdict witnesses are 100/101, 001/011 and 001/101. Thus the nonadaptive optimum is three. Without the promise the general theorem gives three even adaptively.

This is an exact deterministic finite information requirement, not an empirical claim about whether any such promise actually holds in signal data or a proposal to infer one after observing the test. Scores and weights are known; only the eligibility bits cost queries. Exact Python replay covers finite examples. The accompanying Lean receipt checks finite arithmetic and the policy/witness, not the general adversary proof.
