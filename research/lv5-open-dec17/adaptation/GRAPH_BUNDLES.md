# Joint reference support, graphic rank, and the seal

The [paired-query protocol](COMPLEMENTARY_BUNDLES.md) extends to an arbitrary simple query graph \(G\). A precommitted bundle \(S\) of points costs \(|S|\) tickets; their current readings \(Y=X+E\) are over \(\mathbb F_2\). The raw word \(X\) is arbitrary and inaccessible otherwise. Independent of the arbitrary choice of \(X\), the calibrated legal joint offsets \(E\) lie in a finite set \(\mathcal E\); there is no probability model for them. A late query \(ij\in E(G)\) requests \(X_i+X_j\), with an exact answer or explicit abstention. All current read-dependent state crossing the seal fits in \(B\) bits. The following count is for uniform test words and the uniform average over edges (equivalently a worst fixed sequence when randomized graph symmetries act transitively on edges). Uniform worst-edge coverage on a graph without this symmetry is not inferred from an average.

## 1. The two separate ranks

Make an effective graph \(H\) on \(S\), keeping only requested edges \(ij\) whose offset \(E_i+E_j\) is constant across the calibrated joint support. This is equivalently orthogonality to the span of differences of legal offset words. An unmeasured endpoint can vary without changing a transcript. An edge with an uncalibrated offset is likewise ambiguous even with the full observed transcript: choose \(X=Y-E\) consistently for each of two legal offsets. Hence neither kind of edge can receive a zero-error answer. For a kept edge subtract its known offset. This is where the within-window joint experiment matters; isolated marginal accuracies do not certify this cancellation.

Define the **rank-constrained edge density**
\[
h(r)=\max\{|F|:\ F\subseteq E(H),\quad r_H(F)\le r\},
\]
where \(r_H(F)\) is the number of edges of a spanning forest of \(F\) (isolated vertices contribute zero). Buying \(S\) first and storing a forest of any maximizing \(F\) attains \(h(B)\): retain the forest differences, then add them along paths to answer \(F\). No anchor or tree edge is a free extra acquisition: all its endpoints are in \(S\).

For any nonlinear seal, fix pre-reading coins, use a fixed legal offset and uniform raw word, and let a seal cell have probability \(p\). Its answerable edges must be constant affine pair differences on that cell, imposing \(r_H(F)\) independent equations. Thus their count is at most \(h(\lfloor\log_2(1/p)\rfloor)\). Form the piecewise linear interpolation through dyadic points \((2^{-r},2^{-r}h(r))\) and \((0,0)\). It majorizes the mass-weighted cell count between dyadic knots: the step-bound slope \(h(r)\) dominates the interpolation slope \(2h(r)-h(r+1)\), and the two agree at the right endpoint. Its least concave majorant is therefore a general Jensen upper certificate (multiply its value at \(2^{-B}\) by \(2^B\)). If the successive increments of \(h\) obey
\[
h(r+2)-h(r+1)\le 2[h(r+1)-h(r)] ,
\]
the interpolation is already concave and the exact optimum is \(h(B)\). This theorem is not assuming the same answerable subgraph in every label cell.

## 2. An exact class: cactus graphs

In a simple cactus, each edge belongs to at most one simple cycle. If the effective graph is a cactus, let \(R\) be its full forest rank and let \(d_1\le\cdots\le d_c\) be its cycle lengths minus one. Then
\[
h(r)=s+\max\{j:\ \sum_{\ell=1}^j d_\ell\le s\},\qquad s=\min(r,R).
\]
A subgraph's surplus edges above its forest rank are precisely its number of retained whole cycles: deleting one edge from each retained cycle leaves a forest. Whole cycles are edge-disjoint and their joint rank is the sum of their lengths minus one, so the cheapest cycles give a necessary condition. For sufficiency take the cheapest admissible cycles and extend a forest basis of their union by rank-increasing edges up to \(s\), without deleting its cycle surplus. The increments are one or two until saturation, then zero, so the dyadic criterion holds. Deleting observed or uncertified edges preserves the cactus property. This gives a joint cost/coverage frontier: take the upper concave hull over width/score pairs \((|S|,h_S(B))\) of legal bundles. Rational mixtures can be implemented with the same hidden-phase balanced templates and deterministic prefix reserve as in the earlier theorem; the converse uses the per-bundle certificate in expectation and then the actual pathwise budget. This is an exact **uniform-average** frontier, and edge-transitive symmetry converts this to uniform worst-pair coverage when the supported hardware and error contract respect those symmetries and the kept differences are certifiable. Arbitrary weighted graphs are not covered by that shortcut.

For a connected single-cycle graph of cycle length \(g\), when all its own edges have calibrated offsets, the best fixed-width \(k\) has \(s=\min(B,(k-1)_+)\), and score \(s+1[k\ge g,\ B\ge g-1]\). For \(k<g\), choose a connected \(k\)-vertex tree; for \(k\ge g\), start from the cycle and add adjacent vertices. Rank and cycle necessity give the opposite inequality. For a bare cycle, rotation symmetry makes this a worst-edge guarantee, not just an average.

## 3. Closure is exact for joint obligations, not arbitrary coverage

Within the same retained connected component, pair answers recover the entire relative word along paths, and legality/known offsets are transitive. Thus **one realization required to answer every edge in a connected subgraph** can be extended to its connected clique closure for free at the decoder: same purchases and same label. Conversely, answering that closure includes the original obligations. In particular full coverage has this invariance.

Fractional per-query coverage is different. With three positions, one payload bit and two paid probes, the path admits exact worst-edge coverage \(1/2\), by purchasing one of its two edges uniformly. Its clique closure admits only \(1/3\), by symmetry and the one-certifiable-edge count. With four paid points and two sealed bits, a four-cycle has exact average certifiable count 2, whereas its clique closure has 3. Here normalized worst-edge coverage happens to be \(1/2\) on both graphs, so the count example is not presented as an additional rate separation. Neither result allows replacing measured-but-uncertified edges by imaginary perfect references.

[Pre-run lock](GRAPH_PLAN.md), [independent exact enumeration](graph_check.py), [results](graph_check.json). No hardware, prior blind data or training runs.
