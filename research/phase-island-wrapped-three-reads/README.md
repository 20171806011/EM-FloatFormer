# A sharp wrap discontinuity for three coherent phase reads

The [unwrapped interval result](https://github.com/20171806011/EM-FloatFormer/commit/4cdaec269e4f26b5f09290aa01c4b22f48e8c9fd) gives error radius w for three parallel equal-width reads with one arbitrary corruption. Replacing the real line by a circle changes that result even in the smallest robust parallel setup.

Use turns, with a full circle equal to 1. The true relative angle is unknown; each of three edge reports lies on the circle. At least two reports have geodesic error at most w, 0≤w≤1/2, and the third is arbitrary. For deterministic point estimates and worst-case geodesic error, the **exact minimax radius** is:

    R(w) = w                         when 0 ≤ w < 1/6
           w + 1/6                   when 1/6 ≤ w ≤ 1/3
           1/2                       when 1/3 ≤ w ≤ 1/2.

At a 60° good-read tolerance, the guarantee jumps from just under 60° to 120°. This is not the risk under randomized estimators scored in expectation or any stochastic hardware error model.

## Proof

A transcript supplies three closed radius-w arcs around the reports. The feasible target set consists of points in at least two arcs. The best possible error on that transcript is half the length of a shortest closed covering arc, equivalently half of 1 minus the length of the largest open empty gap (gap length 0 if the set is the whole circle). This follows because geodesic balls of radius at most 1/2 are exactly the centered closed arcs of length at most 1. A transcript with empty feasible set is out of scope.

If the union of the three read arcs does not cover the circle, cut the circle at an uncovered point and lift to three real intervals of equal width. Sorting their centers, the middle interval contains any point belonging to at least two of them: only membership in the first and third without the middle needs checking, and their intersection is inside the middle. Thus radius w suffices. For w<1/6, total coverage length is less than 1, so this always applies. Coincident reports attain w.

For 1/6≤w<1/4, only the case where the read arcs cover the circle remains. Let the three consecutive gaps between centers be g_i. Every g_i≤2w<1/2, since otherwise its midpoint is uncovered. On each center gap the adjacent read arcs overlap by length 2w−g_i (a point if equality). Here a triple intersection would put all three centers inside an arc of length 2w<1/2, forcing some complementary center gap >1/2, impossible here. Each pair of arcs overlaps only along its shorter center direction, since the opposite center distance exceeds 1/2>2w. The gap between consecutive feasible components is therefore g_i+g_j−2w=1−g_k−2w. In particular the largest such empty gap is at least 2/3−2w because min g_k≤1/3. The radius is at most 1/6+w. Equal spacing of the centers makes all three gaps equal and attains that bound, including equality at w=1/6 where the feasible set is exactly three equally spaced points.

For 1/4≤w≤1/3, the infeasible points belong to at least two **open** complementary arcs of radius v=1/2−w. Their centers are antipodal to the original centers. Some pair of complement centers is at distance at most 1/3, so their intersection contains an open gap of length at least 2v−1/3=2/3−2w (at equality use the trivial radius 1/2). This gives the same upper bound w+1/6. Equal spacing gives exactly three open gaps of that length if w<1/3 and no gap if w=1/3; the complement arcs meet only between consecutive centers and there is no triple intersection. For w≥1/3 equal spacing makes the open complementary arcs disjoint, so every phase is feasible, attaining the universal upper bound 1/2.

## What to test next

Do not silently unwrap each channel to a common branch before comparing estimators. A deterministic validation should include the balanced three-read fixture at and just below 60°, and record whether an independent phase reference actually narrows the feasible set. This analytical control doesn't show that any existing RF dataset has such errors or that this is its best receiver. Standard modulo-angle context: [Singer, Angular Synchronization by Eigenvectors and Semidefinite Programming](https://arxiv.org/abs/0905.3174); no priority claim.

Run `bash reproduce.sh` with Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Five kernel lemmas verify interval and gap arithmetic, not the full circle geometry. A separate exact integer oracle checks the full piecewise envelope for all grid-aligned transcripts at three grid resolutions; read-arc endpoints and cell membership are exact, not floating angular samples. The circle proof establishes the continuous statement.
