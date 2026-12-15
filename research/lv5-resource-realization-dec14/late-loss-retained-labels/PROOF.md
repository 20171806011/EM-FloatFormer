# Exact retained-label budgets for a late binary decision

## Model and result

The known world law is a probability distribution μ on [0,1]. Draw P~μ, then B|P~Bernoulli(P). A writer sees P once and retains Z in a fixed alphabet of size at most M. The writer can use any stochastic kernel Z|P, but that randomness is independent of B given P and only Z is subsequently available; there is no surviving side channel, second observation, or query-dependent writer. After writing, an arbitrary finite action-by-state loss table with entries in [0,1] is revealed. The reader may use it and the fixed known world/encoder and acts optimally. Compare its expected loss to the Bayes optimum with full P. The minimal number of **retained labels** for a tolerance is the resource here, not how many times to observe, a streaming update bound, a measured hardware result, a Shannon rate, or an energy limit.

Let Y=E[P|Z], J(t)=E(P−t)_+−E(Y−t)_+, H=max J and D=the worst excess over all stated loss tables. Use M≥1. For P uniform on a nondegenerate interval [a,b] of span L centered at 1/2, the exact minimax answer is

    inf H = L/(8M²),           inf D = L/(4M²).

The same deterministic equal-width encoder attains both simultaneously. Among encoders with at most M labels these optima are unique, modulo label permutations and null sets. For ε>0 the label budgets are max(1,ceil sqrt(L/(8ε))) for H and max(1,ceil sqrt(L/(4ε))) for D. The minimum fixed-length binary storage is ceil log₂ of the resulting integer, counting the retained alphabet only. Neither optimum can be zero at finite M. The degenerate constant P needs one label and has zero error. If the protocol fixes a smaller loss class, adapt its witness test; the D formula is specifically for **all** finite tables here.

We also give an exact selector for **any** known one-dimensional μ, a density-capped extension, a sharp divisible finite world, and an exact smallest nondivisible example where randomization helps.

## 1. The complete loss class and its finite affine cap

The concave Bayes envelope r(p)=min_a[(1−p)ℓ(a,0)+pℓ(a,1)] is a lower envelope of lines with both endpoint values in [0,1]. Decoder randomization cannot beat the smallest line at p=Y. The raw ideal uses p=P. If λ encodes the nonnegative slope drops of r, with knots t in (0,1), the risk gap is ∫J(t)dλ(t); the affine part cancels since EY=EP. On exchanging active lines at t, the left endpoint increases by tλ_t and the right endpoint decreases by (1−t)λ_t. Therefore

    D = max { ∫J dλ : λ≥0, ∫t dλ≤1, ∫(1−t)dλ≤1 }.

Conversely, for every finite atomic feasible λ, start with left and right endpoint values (0,1) and make exactly those changes in the order of increasing knot. All endpoints belong to [0,1], and consecutive line differences have the sign of t−p, so the resulting lower envelope has the specified slope drops. Endpoints t=0,1 are optional vacuous atoms as J(0)=J(1)=0. Jensen gives J≥0. In particular H≤D≤2H, by a single hinge and total λ mass≤2. If π=EP and m=max(π,1−π), λ=law(Y)/m is feasible. For a reflection-symmetric encoder/world about 1/2, choose an equal-weight pair on a maximizer and its reflection (or mass 2 at 1/2) to obtain D=2H.

There is no continuous LP obstacle: since the encoded call curve is affine between its finitely many centroids, J is convex there. Moving λ on such intervals to their endpoint knots with barycentric weights preserves the two budgets and cannot decrease the reward. The finite primal has an optimum at at most two nonzero weights (at most two nonnegativity-independent budget rows); at most three actions are enough to witness D. Its two-variable LP dual gives

    D = min { A+B : A,B≥0, J(t) ≤ A(1−t)+Bt for all t∈[0,1] }.

For instance D≤d iff some cap l_k(t)=d/2+k(t−1/2), |k|≤d, dominates J; if an optimal dual pair sums to less than d, increase both endpoints equally.

## 2. Sharp continuous lower and matching encoder

Write ρ_j(A)=P(P∈A,Z=j), w_j=ρ_j([0,1]), and b_j=(∫p dρ_j)/w_j on nonempty labels. The local hinge gap is

    J_j(t)=∫(p−t)_+dρ_j−w_j(b_j−t)_+ ≥0,      J=Σ J_j.

At t=b_j the signed first moment vanishes, hence J_j(b_j)=(1/2)∫|p−b_j|dρ_j. A kernel label submeasure is dominated by μ. If μ has density bounded by K, the density of ρ_j is ≤K. Among all densities bounded by K and of mass w_j, the absolute moment about b_j is minimized by filling the interval |p−b_j|≤w_j/(2K) at density K. To see this, subtract the comparison density, then multiply by |p−b_j|−w_j/(2K): the product is nonnegative inside and outside, and the constant term integrates to zero. Extending both densities by zero outside their support permits this comparison even next to an endpoint. The result is

    J_j(b_j) ≥ w_j²/(8K).

Since the largest mass is at least 1/M, H≥1/(8KM²). The feasible λ above gives D≥(1/(8Km))Σ w_j³≥1/(8KmM²), by Jensen after padding empty labels with 0. For uniform μ, K=1/L, m=1/2. For any unequal label masses or any label whose density does not saturate at the centered interval almost everywhere, the equality argument in the relevant bound fails. In the H case, H=1/(8KM²) first forces max w_j=1/M, and hence all w_j=1/M. In the D case equality in Jensen makes all masses equal. Then all local moment bounds must be tight: otherwise that centroid makes H strictly larger, or its positive λ weight makes D larger. When K=1/L these fully saturated intervals have disjoint interiors and cover [a,b] up to null sets, so they must be exactly the equal-width bins.

Conversely, on any interval bin [u,v], its contribution is zero for t outside [u,v], and J_j(t) is nondecreasing up to b_j and nonincreasing thereafter. For t≤b_j use the identity J_j(t)=∫(t−p)_+dρ_j; for t≥b_j use J_j(t)=∫(p−t)_+dρ_j. Except for possible zero contributions at shared endpoints, only one contiguous bin contributes at each t. For a uniform equal bin of width L/M its centroid is the midpoint and its peak is L/(8M²). All centroids have this same peak, so either the feasible λ=2law(Y) or symmetry gives D=2H, exactly the previous lower bound.

For general density bound K on a common support interval of span L, an equal-width bin with centroid b_j has peak at most K min((b_j−u)²,(v−b_j)²)/2, by bounding each one-sided first moment under the density cap. Thus the same encoder gives H≤KL²/(8M²) and D≤KL²/(4M²), with the stated lower bounds valid at any mean. For a nonuniform density these are rate bounds, not claimed sharp constants. Section 3 is exact in that case, without density assumptions.

## 3. Exact capacity selector for any known world law

### Reduction to ordered quantile bins, even against stochastic writers

Let Q be the generalized quantile function of μ on (0,1). Take any writer, discard its empty labels, sort the means b_j in ascending order, and set u_j=Σ_{i≤j}w_i. Replace it with successive quantile blocks [u_{j−1},u_j] of those same masses, with centroid c_j=(u_j−u_{j−1})^{-1}∫Q. The canonical writer samples this quantile coordinate conditionally on P if an atom must be divided. No randomness is needed for an atomless law. The c_j are nondecreasing.

At every cut u_j, ∑_{i≤j}w_i b_i≥∫_0^{u_j}Q(s)ds=∑_{i≤j}w_i c_i: any submeasure of mass u_j has at least the first moment of filling the lowest u_j mass. Explicitly, lift through the randomized quantile coordinate with allocation 0≤h(s)≤1, ∫h=u_j; integrate (Q(s)−Q(u_j))(h(s)−1_{s<u_j})≥0. The two integrated quantiles for the encoded laws are affine between the same u_j and have the same total, hence the inequality holds everywhere. For a law ν with integrated quantile U_ν(u), its put function is

    E_ν(t−X)_+ = max_{0≤u≤1} (tu−U_ν(u)),

by filling exactly where Q_ν≤t. Puts and calls have equal differences at fixed mean. Hence the new quantile encoding has an encoded call curve at least the former one at each t, so it decreases J and every allowable decision-risk gap at once. This does not say that the same ordered masses must optimize distinct objectives. It says the class of quantile encoders suffices against **all** unrestricted stochastic encoders for these objectives.

### Greedy fill for a fixed cap

Fix a nonnegative affine cap l on [0,1] (H≤ε uses l=ε; D≤d uses the l_k from §1). For any 0≤u≤v≤1, the gap of the bin is

    J_[u,v](t) = ∫_u^v (Q(s)−t)_+ ds
                  − [∫_u^v Q(s)ds − t(v−u)]_+.

This is continuous in (u,v,t), including at zero mass. It is monotone under inclusion of bins: for nested bins, use positive-part subadditivity on their signed moments and nonnegativity of the gap of the added measure. On each side of its centroid the gap is convex in t, and it vanishes at t=0 and 1. So a bin is feasible iff its centroid peak is at most l evaluated there (empty bins are feasible). For an ordered partition the bin contributions do not overlap positively at any t: if t is in an atom split into multiple bins, boundaries in value support touch only at t and give zero for those touching contributions. Thus J≤l iff every bin is feasible.

Starting at u, take g(u)=max{v∈[u,1]: J_[u,v]≤l}. This maximum exists by continuity, and g is monotone: if u≤u'≤g(u), the sub-bin [u',g(u)] is feasible, and if u'>g(u) the conclusion is immediate. If any allowed encoder with ≤M labels reaches the final quantile 1 for this cap, the quantile replacement also does; its j-th cut is no greater than the j-th greedy cut by induction. Conversely the greedy cuts give an encoder if they reach 1. Therefore the first step that reaches 1 is the exact minimum label count for the cap; never reaching 1 means no finite feasible count at that cap. For D≤d, the exact answer is the minimum of these counts over |k|≤d. Equivalently finite feasibility is existence of such a k with g_k^M(0)=1. At a fixed M, the threshold is attained: the compact set of padded cuts 0=u_0≤…≤u_M=1 and bounded cap parameters is closed for the original inequalities by the displayed continuity. Selecting k is still an optimization; no complexity guarantee or numerical-certification claim is made for a black-box law.

For a rational atomic world there is an exact, if not necessarily efficient, decision procedure without a mass lattice: enumerate which original atomic-quantile interval contains each cut and which support interval contains each centroid. With N finite atoms, ∫Q is piecewise affine in the cut, and multiplying the centroid feasibility inequality by its positive bin mass gives polynomial inequalities with rational coefficients in the cuts and affine-cap endpoints. Real closed field feasibility decides each finite branch (zero-mass cuts can be dropped). The replay below instead tests the greedy result on finite rational mass lattices; it is not an implementation of this general decision procedure.

## 4. Finite grid: exact divisible case and a strict randomization gain

Let μ have N equal masses at distinct equally spaced posterior values, spacing Δ>0, centered at 1/2. Define Ψ(x)=max_{r∈Z, r≥0} r(x−r) on x≥0, convex and nondecreasing. At integer k, Ψ(k)=floor(k²/4), and for 2r−1≤x≤2r+1 it equals r(x−r) (Ψ=0 on [0,1]).

At a label of mass w, the absolute first moment about the **mean** is at least that about a weighted median, which can be chosen to be a lattice site. In mass units 1/N and distance units Δ, for any integer radius r≥0 the total weighted distance is at least r(Nw)−r²: each site has mass at most 1, and the sum of deficiencies (r−distance)_+ over all lattice sites is r+2∑_{j=1}^{r−1}(r−j)=r² (also zero at r=0). Thus the centroid gap is at least Δ Ψ(Nw)/(2N). This yields the lower bounds

    H ≥ [Δ/(2N)] Ψ(N/M),       D ≥ [Δ/N] Ψ(N/M).

For D, use λ=2law(Y), ΣwΨ(Nw)≥Ψ(NΣw²) by weighted Jensen, and Σw²≥1/M. If M divides N, the deterministic equal consecutive blocks of k=N/M sites have centroid gaps exactly [Δ/(2N)]floor(k²/4). For odd k=2r+1 the two sides contribute equally, with positive sum r(r+1)/2 in scaled units. For even k=2r the positive half-integer distances sum to r²/2. Their gap peaks are equal, so the lower and upper bounds match also for D=2H. If M≥N keeping every original site gives zero. This exhibits a finite-source correction to simply inserting the full span in the continuum formula.

Nondivisible example: N=3 and M=2. The exact stochastic optima are H*=Δ/9 and D*=2Δ/9, not the generic lower Δ/12, Δ/6. By §3, consider just one quantile cut. If it splits the middle atom with fraction α on the left, its two peaks, in units Δ/3, are 1−u and 1−v at t=1/2−Δu and 1/2+Δv, where u=1/(1+α), v=1/(2−α). Their max is at least 1/3, with equality at α=1/2. Their linear interpolation at 1/2 always equals 1−2uv/(u+v)=1/3, because 1/u+1/v=3. A feasible λ of total mass 2 with mean location 1/2 on these knots gives D≥2Δ/9. A cut outside the central atom leaves one bin of mass at least 2/3 with peak at least Δ/6 (by inclusion and the boundary central-atom cut), giving both lower bounds by λ=2law(Y). Symmetric splitting at α=1/2 attains.

For deterministic writers in the same example, the only two nonredundant forms up to reflection/set names are isolating an end or isolating the middle. Isolating the middle gives just one effective posterior 1/2, with H=Δ/3 and D=2Δ/3. Isolating an end gives H=Δ/6 with a single contributing centroid t=1/2+Δ/2 up to reflection. The dual single-knot expression then gives D=Δ/[3(1+Δ)]. Those are the deterministic minima; both are strictly larger than the stochastic minima when 0<Δ<1/2. The D optima agree at Δ=1/2; the H gap persists.

## Evidence and relation to prior work

* [Varshney & Varshney, Quantization of Prior Probabilities for Hypothesis Testing (2008)](https://arxiv.org/abs/0805.4338) optimizes mean Bayes risk error for prior mismatches in a fixed hypothesis-testing problem. [Varshney (2011)](https://krvarshney.github.io/pubs/Varshney_tsp2011.pdf) characterizes that distortion as Bregman. Here the signal is a posterior observed before the late decision table, its conditional mean is the actual retained posterior, and the maximum is over all bounded finite tables. This is not the same fixed-loss distortion objective.
* [Baker, Quantizations of probability measures and preservation of the convex order (2015)](https://doi.org/10.1016/j.spl.2015.09.001) is prior art for quantile-bin conditional mean quantization and its convex-order properties (including the integrated-quantile characterization); see also [Jourdain & Pagès (2022), Introduction](https://alea.impa.br/articles/v19/19-01.pdf). No claim that quantile binning, its terminology, or convex order is new. The specific calculations above are for the stated minimax retention task.
* The written proof carries the continuous quantile, probability, convex-order, and finite LP duality arguments. The Lean Std spine checks integer/rational algebra (positive-part subadditivity, Jensen gap superadditivity, cubic capacity, lattice shell arithmetic) and the greedy reachability theorem for natural-coordinate cuts under the stated inclusion axiom. The exact Fraction checker independently compares finite primal and dual objectives and tests arbitrary quantile replacements, finite greedy and analytic formulas. It is verification in synthetic mathematical worlds, not data or hardware validation.
