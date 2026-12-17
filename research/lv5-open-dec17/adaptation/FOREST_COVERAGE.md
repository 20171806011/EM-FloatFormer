# Exact asymmetric coverage for effective forests

In [the graph protocol](GRAPH_BUNDLES.md), keep the edges whose endpoints were jointly acquired and whose pair offset is constant on the calibrated joint error support. Start with an **effective forest** \(H\) on all candidate points before restricting to a purchased subset. The offset relation is fixed over the covered acquisition context, and arbitrary legal masks within that relation are allowed. The late edge is fixed independently of this packet's private coins. Sealed payload is \(B\) bits, instantaneous purchase width is \(K\), each point costs one, and the controller may refuse but never give a wrong bit. We seek simultaneous lower bounds \(p_e\) for every fixed word and each individual edge, not an average over edges.

## 1. Complete vector region and a polynomial oracle

The achievable vector and ticket region is the downward closure in coverage and upward closure in allowed cost of mixtures of the points
\[
({\bf1}_F, |V(F)|),\qquad F\subseteq E(H),\quad |F|\le B,\quad |V(F)|\le K.
\]
Here \(V(F)\) counts distinct endpoints, and empty selection costs zero. A sufficient bounded quiet reserve converts rational mixture costs into hard prefix rates by the balanced hidden-phase schedule from the earlier notes; the converse uses the actual prefix cap and the uniform-word test. Values at irrational parameters can be approached by rational mixtures (and the exact region is understood in closure). Every kept edge of \(F\) needs its paid endpoints in the same window; its true difference can then be retained directly. This meets coverage pointwise in the arbitrary word.

For necessity fix the pre-packet bundle and all pre-record coins, test uniform independent raw bits with a fixed admissible offset. Each label cell \(C\) of probability \(q_C\) fixes the parity of every edge it can answer; in a forest these equations are independent. Their number is at most \(-\log_2 q_C\). Averaging proves that the sum of the individual edge-answer probabilities is at most the label entropy, hence at most \(B\). Each such probability is at most one and only present edges of the induced forest have positive probability. This is the uniform matroid polytope: its extreme points are incidence vectors of subsets of size at most \(B\) (if any coordinates are fractional, shift a pair of fractional coordinates in opposite directions, or shift the sole fractional coordinate under slack; an integer \(B\) excludes a lone fractional coordinate on a tight face). Thus a mixture of deterministic edge subsets reproduces this vector on the uniform test and costs no more than the original bundle, by dropping every unused point. Averaging over bundles yields necessity. This also shows why a nonlinear seal cannot improve this vector region. No symmetrization of the underlying nonuniform task graph is assumed.

A support oracle is polynomial rather than enumeration of all subsets. Root each tree; at a vertex use a table indexed by whether its parent edge is selected, number of selected descendant edges, and number of occupied vertices in its subtree. Merge child tables over whether their connecting edge is selected; add that edge's weight and count it once. Count the vertex once iff a parent or child edge is used. Combine components by convolution, truncate counts at \(B,K\), and optionally subtract the ticket price times the occupied-vertex count at the end. This gives exact linear optimization, including asymmetric edge weights and a cost multiplier, over the finite generators. It provides separation for the full convex region without listing it explicitly.

## 2. Exact small-width fractional matching form

At \(K=3,\ B\ge2\), distinct selected edges can only be two adjacent edges, a single edge, or none. Make the graph whose vertices are task edges and whose edges are adjacent task pairs. There is a feasible coverage vector \(p\) at hard prefix ticket rate \(a\) precisely when there exist nonnegative pairing masses \(x_{ef}\) on this adjacency graph with
\[
\sum_{f:\,ef\ \rm adjacent}x_{ef}\le p_e,\qquad
P-M\le1,\qquad 2P-M\le a,\qquad
P=\sum_e p_e,\quad M=\sum_{\{e,f\}}x_{ef}.
\]
Necessity follows by shrinking each generator's returned subset at random, if needed, to attain exactly \(p\), then removing unused endpoints. Pair actions have mass \(M\); singleton residual mass is \(P-2M\). Their combined mass is \(P-M\), and they cost three and two tickets respectively. Conversely buy each pair with probability \(x_{ef}\), each singleton with its residual probability, and abstain without buying in the remaining mass. Thus the maximum fractional matching mass with the edge coverage counts as capacities is the resource worth optimizing—not an equal-probe or average-coverage heuristic.

For the three-edge path, end edges never fit in one purchase, so \(p_1+p_3\le1\); the middle edge can pair with either end. At common coverage \(r\), \(P=3r\) and \(M\le r\) because both pair actions consume middle-edge mass. Hence \(r\le\min(1/2,a/5)\), attained by splitting matching mass \(r\) equally between the two adjacencies and using the resulting residual singletons. At full width budget the best average is \(2/3\), while the worst-edge optimum is only \(1/2\). For a three-leaf star every two edges are adjacent; assigning each pair probability \(1/3\) instead attains common \(2/3\) at three tickets per packet. A missing joint-offset certificate on one branch removes precisely those affected edges from the effective graph before any of these coverage constraints are applied; extra tickets cannot recreate them.

[Pre-run lock](FOREST_PLAN.md), [exact checks](forest_check.py), [outputs](forest_check.json). No prior data, physical reads or device actions.
