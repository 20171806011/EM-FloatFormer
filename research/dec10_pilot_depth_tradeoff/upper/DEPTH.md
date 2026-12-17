# Trading feedback rounds for pilot energy: ordered residual uncertainty

Same sign cube, fresh bounded bias on each shot, equal unit local error and gain as in the two-shot theorem. Write 0<b≤1, T=1+b, and let E_d be the infimum of the hard pilot budget with at most d shots. The distinction here is between **one** follow-up and **several**, not just preselection versus feedback.

**Three shots are strictly cheaper than two.** At n=30,b=1/2 the exact two-shot infimum is 38. Three shots have infimum at most 147/4 = 36.75 and an explicit feasible hard budget 151/4 = 37.75. The latter beats even the *infimum* of all two-shot protocols.

**Why.** Start with uniform pilots almost as cheap as the local error radius. The words compatible with the resulting report are a monotone chain, not a smaller unstructured cube. In the ordering by increasing compatible bias, each adjacent transition flips a nonempty group of signs from + to −; no group overlaps another. Number the words 0 to m−1. The transition from j−1 to j has a physical representative coordinate that is − if and only if the true rank is at least j. Driving that representative just above T on a fresh shot therefore tests an exact rank threshold. Simultaneous tests at multiple boundaries also work: each representative has absolute half-gap > local radius + common-bias radius, and its raw sign is reliable even under a common adversarial offset. Computing the feasible set and representatives from a prior report is allowed; no external rank information is supplied.

For the concrete example choose h=1/32 and use first amplitude 1+b/4+h at all 30 coordinates. Since each transition consumes at least 2(a−1) of the 2b bias span, at most four words remain. Two more shots of amplitude T+h suffice, each on the changing coordinate of a middle transition in the *remaining* ordered list. One shot locates the half, the next resolves the surviving pair. Prefix lengths 0 or 1 cost nothing extra. The total is at most 30(1+1/8+1/32)+2(3/2+1/32)=151/4. Letting h↓0 gives the infimum upper 147/4. For the comparator, the k-th two-shot budget at these parameters minus 38 equals (3k−7)(k−2)/(2(k+1)), nonnegative for integral k≥0 and zero at k=2.

**General depth bound.** For any integers c≥2, q≥1, use a=1+b/c^q+h. The posterior chain has length ≤c^q (and ≤n+1). Divide it into at most c successive blocks of length at most c^(q−1). Probe one representative at every internal block boundary simultaneously, paying at most (c−1)(T+h). The pattern of signs identifies the block. Repeat q times with successively smaller block sizes; nothing is charged for a nonexistent boundary. Consequently

    E_{q+1}(n,b) ≤ n + nb/c^q + q(c−1)T.

For fixed positive b and fixed q choose c of order n^(1/(q+1)). This gives E_{q+1}−n = O_{b,q}(n^(1/(q+1))). In particular E₃−n has a cube-root upper bound, whereas E₂−n grows as 2√(nbT)+O_b(1): the exact formula rewrites as n−T+min_{j=1,...,n}(nb/j+Tj); AM–GM is the lower bound and rounding the minimizer gives the upper. For the unrestricted fixed-depth lower bound, see [the companion proof](../lower/ROUND_TRADEOFF.md).

**Unrestricted feedback.** Instead take a=1+h. Each coordinate can change only once along the chain, so even without the bias-gap count, it always has m≤n+1 words. Binary-search with one representative per subsequent shot: m becomes at most ceil(m/2) until one word survives. With q=ceil(log₂(n+1)),

    n ≤ E_∞(n,b) ≤ n + (1+b)ceil(log₂(n+1)).

For the lower bound use the admissible zero-bias submodel. Give outputs zero whenever a channel's absolute amplitude is ≤1, and its true noiseless ideal otherwise. If a coordinate never gets >1 on this legal path, its sign flip shares the entire path. Every terminating correct path under this adversary must spend >1 on each axis. At n=4095, b=1/2 the adaptive upper is 4113 while the exact two-shot infimum is 311121/74>4204. This separates **excess budget over n**, not the leading coefficient of total energy. We do not claim the logarithmic overhead is optimal, a tight three-shot value, finite-computation decoding, or measured hardware energy.

**Verification.** `DepthBonus.lean` contains seven declarations: binary split bounds, existence of a rank-test decision tree with depth q for all m≤2^q, the exact sign of the 30-axis comparator polynomial and strict separation of the rational bounds, and the integer c-way threshold partition and digit-identification lemmas. The conversion from a physical sign chain into rank-threshold queries, asymptotics, and the general protocol upper bounds are written, not end-to-end Lean. `depth_replay.py` reconstructs each hidden word through physical transition representatives for all normalized ordered groups through six axes and checks the rational examples. The source of the chain property is the same first-shot interval geometry as in [the two-shot proof](../../dec10_pilot_exact_threshold/two_shot/TWO_SHOT.md).

From this folder with Lean 4.19.0 and Python 3:

    bash check-depth.sh

For a non-PATH installation, point LEAN to the binary. No external packages or network are needed.
