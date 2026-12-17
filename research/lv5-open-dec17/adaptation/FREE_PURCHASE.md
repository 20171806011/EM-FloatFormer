# Does free purchasing erase the nonlinear advantage?

Use [the weighted two-group packet model](ASYMMETRIC_BUNDLES.md): an exact bit or refusal, the late query fixed independently of the current private draw, a \(B\)-bit joint payload seal, one ticket per measured point, and the certified common mask within each group's acquisition window. Menus in this note permit **any subset** subject to the stated width caps. No result is claimed for measurement-value-adaptive choices within a packet.

## 1. A free-purchase equivalence region

Suppose the group with higher per-edge weight has at least \(L=\min(B+1,K)\) available points, where \(K\) is the total instantaneous width limit. The exact optimal weighted support is \(w_{\max}\binom L2\min(1,a/L)\), for hard prefix rate \(a\) and an adequate quiet reserve. For \(L<2\) it is zero.

Indeed, ignore the missing cross-group edges and raise every legal edge's weight to \(w_{\max}\). The more permissive complete-graph model from [the fixed-bundle result](COMPLEMENTARY_BUNDLES.md), tested on uniform raw bits and masks zero, bounds per-bundle edge reward by \(w_{\max}\binom{\min(k,B+1)}2\). Its tightest cost slope is at \(k=L\), and its largest value is there too. Purchasing only from the higher-weight group achieves both bounds with its anchor-relative bitmap and a funded balanced trigger. Uniform within-group permutations convert the average edge score to a fixed-pair certificate. Thus for equal physical capacities at least \(L\), the free-purchase support maximum **for every pair of nonnegative weights** is reached by linear bitmaps; convexification and downward closure imply equality of the two coverage regions. If using coverage probabilities rather than counts of pairs, rescale weights by the known group edge counts first. This does not cover the case when both groups have fewer than \(L\) points.

## 2. A free-subset regime with a strict gap

Take two physical five-point groups, \(B=3\), instantaneous group caps \(3,5\), total width cap \(8\), and **hard average prefix rate 5**. The first group may choose its three points freely from all five, before the measurements. Compare objectives in expected answered-edge counts across each full physical group: uniform permutations give fixed-pair coverages by dividing both coordinates by ten. Use weights \(8/5,1\).

Here is the exact linear coverage-ticket polytope in epigraph form. For any rank allocation \(i,j\) with \(0\le i\le2,\ 0\le j,\ i+j\le3\), its useful vertex is
\[
\big(c(i)+c(j),\ \binom{i+1}2,\ \binom{j+1}2\big),
\qquad c(r)=r+1\text{ for }r>0,\quad c(0)=0 .
\]
Take the convex hull and close upward in upper-budget coordinate and downward in guarantee coordinates. This description also applies to arbitrary affine binary payload maps: the recoverable internal pair vectors from the two groups span subspaces on disjoint coordinates, of ranks \(i,j\) with total at most \(B\). In each group a graph of rank \(i\) has at most \(\binom{i+1}2\) edges and needs at least \(i+1\) points when \(i>0\). For an affine seal all nonempty label fibers have the same translation kernel, so selectively abstaining cannot enlarge this set of edges. Each displayed generator is attained by local bitmaps, and finite rational mixtures fit the hard prefix contract via a rotated template plus bounded escrow. These arguments address free choice of both probe count and group split, not just a fixed eight-point bundle.

In the specified weighted projection, the hull has vertices \((0,0),(3,24/5),(4,6)\), then is flat at 6. In particular no linear policy, even with additional tickets or a history-dependent mixture, reaches a score above 6.

Mix the nonlinear eight-probe protocol of [the previous note](ASYMMETRIC_BUNDLES.md) with the four-probe complete bitmap from the second group, using a private uniform phase of a period-four template (one eight-probe packet, three four-probe packets). The nonlinear block has edge-count vector \((9/4,5/2)\). The mixed vector is \((9/16,41/8)\), and its weighted score is **\(241/40>6\)**, at average cost exactly five. Each prefix of \(t\) operating ticks costs at most \(5t+3\) for every phase; set aside three credits in a quiet preamble and reserve the full bundle before each acquisition. Thus the separation persists even though purchasing the eight-probe bundle on every event is unaffordable. It needs the asymmetric per-group instantaneous caps in this example. It does not establish a separation for equal unrestricted group capacities for \(m<B+1\).

[Prespecified certificate](FREE_PURCHASE_PLAN.md), [replay](free_purchase_check.py), [output](free_purchase_check.json). No field sensors, original data, or learning runs.
