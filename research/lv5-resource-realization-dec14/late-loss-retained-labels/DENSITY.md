# Sharp high-rate constants for nonuniform densities

This is a written consequence of the ordered-quantile and affine-cap selector in PROOF.md. It adds a sharp asymptotic density extension, not a general finite closed form. Assume P has a continuous density f on its support interval [a,b] strictly inside (0,1), with 0<f_min≤f≤f_max on [a,b] and zero off it. Continuity here refers to the restriction to the interval; endpoint jumps against the zero exterior are permitted.

For |k|≤1 put c_k(p)=1+k(2p−1), and A(k)=∫_a^b √[f(p)/c_k(p)]dp. Let H_M and D_M be the minima over the same unrestricted writers as in PROOF.md. Then

    lim M² H_M = A(0)²/8,
    lim M² D_M = (min_{|k|≤1} A(k))²/4.

Each constant has a matching sequence of deterministic interval encoders. For H split equal increments of ∫√f. For D choose a minimizing k and split equal increments of ∫√(f/c_k). This k is used to design the writer with known world and tolerance; it is not supplied by the eventual loss table.

**Proof.** For an interval I=[u,v] and its conditional mean m_I let w=v−u and h_I be the unnormalized gap at m_I. The left and right absolute first moments are identical and each equals h_I. Thus if f_I^- and f_I^+ bound f on I, both one-sided triangle areas imply

    f_I^- w²/8 ≤ h_I ≤ f_I^+ w²/8.

For the lower bound use the larger distance between m_I and an endpoint; for the upper use the smaller. If a_I(k)=∫_I √(f/c_k), then

    w² f_I^-/max_I c_k ≤ a_I(k)² ≤ w² f_I^+/min_I c_k.

The f- and c-bounds have uniformly vanishing relative oscillation as w→0: f is uniformly continuous and bounded below, every c_k is 2-Lipschitz, and c_k≥2 min(a,1−b)>0 on the support. Hence h_I/c_k(m_I)=a_I(k)²(1+o(1))/8 for shrinking intervals, uniformly in k.

Write E_M(k)=min_partitions max_I h_I/c_k(m_I), using continuous interval cuts; these are exactly the possible quantile cuts since f>0. Equal a_I(k) makes max_I a_I(k)=A(k)/M and sizes O(M^-1) uniformly, hence E_M(k)≤(1+o(1))A(k)²/(8M²). Conversely an optimizing partition exists by compactness and must have widths O(M^-1), from the same upper bound, the lower triangle bound and c_k≤2. Some interval has a_I(k)≥A(k)/M (pad empty cells if needed). This gives the uniform reverse bound. The selector in PROOF.md states H_M=E_M(0) and D_M=2 min_k E_M(k), so the claimed limits follow. For Lipschitz f on this support, all relative o(1) terms can be bounded by O(1/M).

**Interpretation and an exact-rational family.** If the world density is reflection-symmetric about 1/2, A is even and convex, so its minimum is at k=0 and D_M/H_M→2. If a>1/2, A is strictly decreasing and the minimum is at k=1, so the leading D constant is strictly smaller than twice the H constant. In fact for support entirely above 1/2 every useful hinge knot is to the right of 1/2, so the slope-budget with coefficient t is the only binding constraint and D=max J(t)/t even at low rate.

For instance take a=9/16, b=49/64, f(p)=C p on [a,b], C=2/(b²−a²). The limits are rational:

    M² H_M → C[(7/8)^3−(3/4)^3]²/18,
    M² D_M → (b−a)² C/8 = (b−a)/[4(a+b)].

The D encoder in this family is equal-width because f/c_1 is constant. Its exact rational risk is checked in the replay; those calculations verify the selected construction with explicit bounds but do not prove the asymptotic converse (the argument above does).
