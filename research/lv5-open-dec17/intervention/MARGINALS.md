# Exact finite-marginal synthesis: a Hermite-root second-order law

A separate consequence of the shared-record construction in **REUSE.md**. This note concerns a stronger requirement than joint task success. One message generates a **common output vector**; every set of at most k coordinates of that vector must agree exactly in distribution with a prescribed product channel for every input. Nothing in this statement gives a second-order converse for arbitrary interactive question-answering policies that never produce such a vector.

## 1. Statement

Let W(y|x) be a fixed finite classical channel. A stochastic encoder sees xⁿ, writes one of at most 2^B labels, and a decoder using that label and optional independent private coins outputs Yⁿ. There is no uncharged shared tape. All fixed program descriptions are public. For every permitted input and every index set J with |J|≤k require the exact conditional law

    Pr(Y_J=y_J | xⁿ) = ∏_{i∈J} W(y_i|x_i).

Here k≥1 is a **fixed** integer as n grows. Let B_n(μ) denote the least hard width for all words of the empirical input law μ, and B_n the least width for all words. Define, in bits,

    Q=μ W,        L_x(y)=log₂[W(y|x)/Q(y)],
    I(μ)=Σ_x μ_x E_{W_x} L_x,     V(μ)=Σ_x μ_x Var_{W_x} L_x.

Omit zero-mass input rows and impossible outputs. V is the **conditional** variance, not the variance of the row means. Put C=max_μ I(μ), V_max=max_{μ:I(μ)=C} V(μ). Write He_j for the monic probabilists' Hermite polynomial (He₀=1, He₁=z, He_{j+1}=z He_j−j He_{j−1}), and r_j for its largest root. Set j=⌈k/2⌉.

**Theorem L.**

    B_n(μ) = n I(μ) + r_j √[n V(μ)] + o(√n),                        (1)
    B_n    = n C    + r_j √[n V_max] + o(√n).                       (2)

The error in (1) is uniform over the n-types for this fixed W and k. The converse allows randomized decoding of the common vector. The direct construction uses one deterministic vector per label. For k=1,2 the o(√n) in both formulas can be replaced by O(log(n+1)); see Section 6.

For a binary symmetric channel with crossover d∈(0,1/2), (2) uses C=1−H₂(d) and V_max=d(1−d)log₂²[(1−d)/d]. The coefficient r_j is 0 at k=1,2; 1 at k=3,4; √3 at k=5,6; and √(3+√6) at k=7,8. The change arises from the number of exact marginal constraints, not from selecting a tolerable probability of an exceptional input. For this channel the remainder after the two displayed terms is positive of order log n at **every** fixed k; see Section 7. These are asymptotic statements, not finite-n integer thresholds.

## 2. Preparatory facts for varying types

We can work along any sequence of types, taking subsequences as needed. Write m_x=nμ_x. After passing to a subsequence assume μ converges to μ_* and each m_x either stays bounded or tends to infinity. This suffices for uniformity: a sequence violating (1) by a fixed multiple of √n would have such a subsequence.

For each input word of the type let P=∏_i W_{x_i} be the **target** product output law. It need not equal the actual decoder law beyond the k specified marginals. Under P the information density

    S_n = Σ_i L_{x_i}(Y_i)

has mean nI(μ) and variance nV(μ). On supported rows each |L_x(y)| is bounded by a channel constant plus log₂(1/μ_x) because Q(y)≥μ_x W(y|x). Thus I and V extend continuously at zero input masses, using t log²(1/t)→0.

In every row x of diverging size with s_x≥2 positive output probabilities, drop one redundant count and center the remaining multinomial counts about their means. The one-trial covariance on these s_x−1 coordinates is positive definite. Whiten by its inverse square root and divide by √m_x. Combine the rows into a vector Z_n of some fixed dimension D. Its distribution under P converges in **every fixed moment** to a standard D-dimensional Gaussian Z. This follows by expanding products of centered sums: exact pairings survive after normalization, terms with singleton factors vanish and terms with fewer distinct summands tend to zero. Different rows are independent. Rows of bounded size are left untouched; single-output rows have no fluctuations. Consequently

    S_n = nI(μ) + √n a_n·Z_n + O(log(n+1)),                        (3)

uniformly in the bounded rows, with a_n converging to a vector a of norm √V(μ_*). Indeed row coefficients are the whitened-coordinate linear score coefficients times √(m_x/n); for a vanishing row even √μ_x log(1/μ_x)→0. Centered bounded-row contributions are O(log(n+1)). In particular if V(μ_*)>0, (S_n−nI(μ))/√[nV(μ)] converges in each fixed moment to a standard normal. If D=0 there is no Gaussian term.

## 3. Converse

**First order without any variance assumption.** Give Xⁿ the uniform distribution on its type. Its entropy is at least nH(μ)−|X| log₂(n+1), by the usual multinomial type bound. For the actual output law, subadditivity and conditioning give H(Xⁿ|Yⁿ)≤Σ_i H(X_i|Y_i). Every pair (X_i,Y_i) has law μ W by the one-coordinate requirement. Data processing through the label gives B≥nI(μ)−O(log n). This already suffices when V(μ_*)=0 or j=1.

**Positive variance.** For any fixed input of the type, every actual moment of S_n through degree k equals the target moment. Expanding a power of S_n uses at most that many distinct coordinates. Put U=(S_n−nI(μ))/√[nV(μ)], r=r_j, and T(z)=He_j(z)/(z−r). For any fixed η>0, the polynomial

    (z−r+η) T(z)²

has degree 2j−1≤k and positive limiting expectation under the actual law. Indeed for a standard normal G, orthogonality gives E He_j(G) T(G)=0, and η E T(G)²>0. On the nonpositive side z≤r−η this polynomial is nonpositive. On the actual support |U|≤O(√n log(n+1)) because the variance stays positive and impossible outputs have zero probability. Thus uniformly over all input words of the type,

    Pr{S_n ≥ nI(μ)+(r−η)√[nV(μ)]} ≥ (n+1)^(−O(1)).                       (4)

This polynomial lower bound is enough; the actual high-order law need not converge to a Gaussian.

**Counting with a stochastic decoder.** For each output word yⁿ in the support of Qⁿ, the expectation over iid μ inputs of the likelihood ratio 2^{S_n(xⁿ,yⁿ)} equals one, with zero for impossible pairs. Outside that output support no permitted input can generate the word. Conditioning on the input type costs at most (n+1)^|X|. Therefore for a fixed output word the type-uniform fraction of inputs with S_n≥s is at most (n+1)^|X| 2^(−s). For each message, bound its conditional encoder probability by one and average this estimate against its decoder distribution. Summing over all messages gives

    Pr{S_n≥s} ≤ 2^B (n+1)^|X| 2^(−s).

Together with (4), and then letting η decrease to zero, this is the desired converse. It does not rely on the output of each label being deterministic.

## 4. Direct part: a collection of count shells with exact moments

The proof needs support in a controlled halfspace while retaining enough spread to synthesize *all* coordinate marginals, not just the information-density moments.

**Gaussian halfspace fact.** Let b>r_j and let G be a standard normal. Any nonzero real polynomial g of degree at most k nonnegative on (−∞,b) has E g(G)>0. Here is a proof. The monic He_j is orthogonal to all lower degrees for the standard Gaussian (by integration by parts). It has j simple real zeros: otherwise the polynomial formed from its distinct real sign-change zeros has degree less than j and multiplies He_j to a nonzero function of constant sign, contradicting orthogonality. At these zeros use Lagrange interpolation and integrate the basis polynomials. The resulting quadrature is exact through degree 2j−1 by division by He_j. Each weight is positive by testing the square of the corresponding Lagrange basis polynomial. For degree at most 2j−1, zero expectation of g would force g to vanish at all j interior nodes; each such zero has even multiplicity, impossible. For degree exactly 2j its leading coefficient must be positive by nonnegativity on the left ray. Subtract that coefficient times He_j², apply quadrature to the remainder and restore the strictly positive Gaussian integral of the removed term. This proves the fact.

In D dimensions the same strict positivity holds for nonzero polynomials of total degree at most k nonnegative on the open halfspace a·z<||a|| b when a≠0. Rotate, integrate over the other coordinates and apply the one-dimensional result. The averaged polynomial cannot be identically zero, since a nonzero polynomial nonnegative on an open halfspace must be strictly positive somewhere there. If a=0 use all of ℝ^D instead.

**Finite interior points.** Write v(z) for all nonconstant monomials through degree k. The Gaussian moment vector E v(Z) lies in the interior of the convex hull of v(z) for points z of this halfspace. In fact every unit direction has strictly positive inner product with some v(z)−E v(Z); otherwise the preceding positivity fact is contradicted by a centered nonconstant polynomial. These strict inequalities cover the unit sphere in coefficient space, so finitely many points already suffice by compactness. Their convex hull contains a fixed neighborhood of the target. Add a finite set of points within the same open halfspace unisolvent for polynomials of degree at most 2k (the evaluation functionals span the dual since a polynomial vanishing on an open set is zero).

For large n round each of these finitely many points to a feasible vector of normalized row counts Z_n. This is possible because the fixed row probabilities are positive on their supports and all represented row sizes diverge. The mesh tends to zero. The neighborhood property and nonsingularity of the interpolation matrix persist. Since E_P v(Z_n) tends to the Gaussian moments, one can assign probabilities to the rounded points matching E_P v(Z_n) **exactly**, with each probability bounded below by a common positive constant. To see the last assertion allocate a sufficiently small equal mass to every point first; the residual normalized target is still in the neighborhood.

Construct a law R on output words by taking this count lottery and, given the chosen counts, using the corresponding conditional product-target law. Within each represented row this is uniform assignment of the output multiset; unrepresented rows keep their original independent law. For any statistic involving at most k positions its conditional expectation given these counts is a polynomial of total degree at most k in the normalized counts. For an indicator this follows by sampling without replacement, multiplying falling factorial counts divided by fixed falling factorial group sizes. Thus R has exactly the requested coordinate marginals.

**Uniform spread over test directions.** For any statistic F in the span of nonconstant products of centered one-coordinate orthonormal basis functions through degree k, with E_P F²=1, one has E_R F=0 and

    E_R F² ≥ c > 0                                                           (5)

uniformly over the direction and n along this subsequence. Indeed the conditional expectation of F² given counts is a polynomial through degree 2k. Interpolate it at the rounded unisolvent nodes. Its expectation under the target P is a linear combination of its nonnegative values there, with coefficients uniformly bounded: the interpolation matrix tends to an invertible matrix and target moments through degree 2k stay bounded. Since this expectation is one, at least one node value is bounded below; that node has positive mass bounded away from zero in R. This extra interpolation step avoids the incorrect assertion that matching k moments automatically matches second moments of all degree-k statistics.

**Likelihood bound.** The target probability of each selected count shell is at least (n+1)^(−O(1)). Each represented multinomial row differs from its mean by O(√m_x) in counts, so the divergence from its fixed supported row distribution is O(1/m_x); use the multinomial type bound and multiply over finitely many rows. Thus R/P≤(n+1)^O(1). By (3) the maximum information density on the selected shells is at most

    nI(μ) + √n [r_j √V(μ_*) + η] + o(√n),                                  (6)

choosing b>r_j sufficiently close to r_j for the given η. When a=0, bounded normalized nodes give o(√n) deviations. If D=0 simply set R=P, use (5) directly and (3) without a Gaussian term.

## 5. Turning the shells into one public list

For clarity, the following elementary selection argument is also useful when the estimates are polynomial rather than constant. Use the product feature basis from Section 4 of REUSE.md, with dimension D_n=O((n+1)^k) and maximum vector norm L_n=(n+1)^O(1). Every supported one-coordinate probability is bounded away from zero on its row. Suppose R has the exact desired moments, satisfies E_R F²≥c_n≥(n+1)^(−O(1)) for every unit direction and has R/Qⁿ≤2^T on its support. Then for any such F, E_R F_+≥c_n/(2L_n), and

    R{F>c_n/(4L_n)} ≥ c_n/(4L_n²).

An independent Qⁿ draw therefore hits this event inside the target support with probability at least 2^(−T)c_n/(4L_n²). A Euclidean net of radius c_n/(8L_n²) has size at most (1+16L_n²/c_n)^{D_n}. A union bound over all words of the type and all net directions shows that some list of 2^T(n+1)^O(1) draws has a positive-direction witness for every direction at every input. The net error is at most c_n/(8L_n). For a deterministic target include its unique point as a required hit. By separation, zero lies in each input's convex hull of supported feature vectors from the list. A lottery over its list entries matches the desired low-degree moments exactly, hence all the stipulated marginals. The decoder merely outputs the chosen entry. The list is shared across all input words of that type.

Apply this with T given by (6) plus O(log n). Let η tend to zero after taking the limiting upper bound. This proves (1) by the subsequence argument. There are polynomially many input types, so a type tag of O(log n) bits suffices for combining the lists. Conversely a code for all words must work for each type. Maximizing (1) over types gives (2): any limiting maximizing type must achieve C, and a maximizing-dispersion capacity input can be approximated by types within O(1/n) in total variation. The loss in I is O(log(n+1)/n) by finite-alphabet entropy continuity, and V is continuous. □

## 6. A logarithmic remainder for one or two coordinates

For k≤2 the lower bound in Section 3 already has logarithmic remainder. The following construction gives the matching upper estimate nI(μ)+O(log(n+1)) uniformly over types. It replaces the Gaussian construction only in this section. Constants may depend on the fixed positive entries of the channel. We construct a row-independent distribution of output counts and, conditional on counts, draw a uniform arrangement in each row. We match mean and covariance exactly. As in Section 4 this suffices for every pair of coordinates, including across rows.

Consider one input row of size m with supported probabilities p=(p₁,…,p_s), s≥2, and scores L_i=log₂(p_i/Q_i). Small rows m≤M, for a fixed sufficiently large M, can use their exact original multinomial law. A singleton-support row is deterministic. For larger rows:

1. Start with counts A obtained by unbiased integer rounding of mp, with each coordinate rounded up or down and totals preserved. Such a lottery follows by splitting a vector of fractional parts of integer sum along differences of two fractional entries until integral. Independently add a bounded zero-mean integer perturbation: choose each of the first s−1 entries uniformly in {−2,−1,0,1,2} and adjust the last so the total is unchanged. Continue to call this sum A. Its covariance is bounded. At least one original rounding outcome has probability at least 2^(−s), so A includes a translated full five-point grid in each free coordinate, each grid point of probability bounded below. Counts remain nonnegative for large m.
2. Write Σ=m(diag p−p pᵀ) for the target covariance. The matrix Σ−Cov(A) has zero row sums. It is a weighted sum of the pair matrices (e_i−e_j)(e_i−e_j)ᵀ with weights w_{ij}=m p_i p_j+Cov(A_i,A_j)>0 for large m. These weights are O(m). There are J=s(s−1)/2 pairs. For each pair orient the unit transfer vector v=e_i−e_j or its negative so v·L=−D, where D=|L_i−L_j|.
3. Fix a small constant κ>0. For this pair take integers

       u=floor[κ m min(1,max(D,m^(−1/2)))],       v₀=ceil(2J w_{ij}/u).

   Choose an independent perturbation Z as follows. Select this pair with probability w_{ij}/(u v₀)≤1/(2J). Conditional on choosing it, take +u v or −v₀ v with probabilities v₀/(u+v₀) and u/(u+v₀), respectively. Otherwise, with the leftover total probability at least 1/2, set Z=0. This single mixture over pairs has mean zero and covariance Σ−Cov(A). Thus the count vector N=A+Z has the desired two moments and retains the central grid. Choose κ smaller than one fourth of the smallest supported probability and then M large: u≤κ m, v₀=O(√m), and every count is valid. The adjustment may be rare and large; using only a bounded perturbation could not produce a variance growing linearly with m.

It remains to show that the grid has adequate probability and the large shifts cost at most logarithmic overhead in the **reference** measure. For any realization, with D_KL in bits,

    m D_KL(N/m || Q)
      = m D_KL(p || Q) + (N−mp)·L + m D_KL(N/m || p).

The last term is at most C₀ ||N−mp||²/m by the chi-square upper bound on divergence, with C₀ fixed since p has positive supported probabilities. The contribution from A−mp to the linear part is O(log(n+1)), since its size is bounded and |L_i|=O(log(n+1)). For +u v the remaining terms are at most −uD+C₁ u²/m+O(1), with C₁ a channel constant. When D≥m^(−1/2), u≤κ m D and κ may be chosen so C₁κ<1. When D<m^(−1/2), u=O(√m). Either way the increase is bounded. For −v₀ v, v₀=O(√m) and v₀D=O(1+D): this follows from the three regimes D≤m^(−1/2), m^(−1/2)≤D≤1 and D≥1 in the definition of u. Hence this increase too is O(log(n+1)). Bounded rows satisfy the estimate directly. By the multinomial type probability under Qⁿ, uniform assignment within each supported count shell therefore gives the joint bound

    R/Qⁿ ≤ 2^[nI(μ)+O(log(n+1))].

Finally use the central grids to check spread. Conditional expectations of F² are polynomials of degree at most four in the large rows' free counts. Small rows can be integrated out at their original law. The Cartesian product of the translated five-point grids suffices for tensor Lagrange interpolation in these variables. The interpolation coefficients evaluated at any possible counts are bounded by a fixed polynomial in n, because all grid spacings are one and the number of row coordinates is fixed. Their expectations under the original product-target counts have the same bound. As E_P F²=1, some grid point must have conditional second moment at least (n+1)^(−O(1)). Each such node has R-probability bounded below. This gives the polynomial c_n required by Section 5 and proves the logarithmic upper bound. The construction covers k=1 as well as k=2. □

## 7. Every fixed order on the binary symmetric channel: a logarithmic gap

Assume 0<d<1/2 is fixed. Set σ=√[d(1−d)], V=σ²log₂²[(1−d)/d], C=1−H₂(d), r=r_j, and A_n=nC+r√[nV]. For the all-input problem,

    A_n + (1/2) log₂ n − O(1) ≤ B_n ≤ A_n + O(log(n+1)).                    (7)

Thus the logarithmic **order** of the remainder is fixed here. The coefficient on the upper side is not identified. The proof does not require independent decoding errors outside the prescribed marginal sets.

Let D be the Hamming distance between input and output, Z=(nd−D)/(σ√n), so the information density against the uniform reference equals nC+√[nV] Z. Under the target channel D has the Bin(n,d) law. Each fixed moment of Z under this target differs from its standard Gaussian counterpart by O(n^(−1/2)) by the centered-sum expansion of Section 2. Under the actual law moments through degree k agree exactly with this binomial target for every input.

**Lower bound.** Put T(z)=He_j(z)/(z−r) and

    p_n(z)=(z−r+K/√n) T(z)².

By orthogonality and the moment error just noted, taking K a sufficiently large fixed constant makes the actual expectation at least c/√n for some c>0. This uses degree 2j−1≤k. In contrast, hold any reproduction yⁿ fixed and draw the input uniformly over the whole cube, independently of yⁿ. Then D has the Bin(n,1/2) law. The positive part of p_n vanishes except possibly at

    D≤D₀=floor(nd−r σ√n+Kσ).

At D=D₀−ℓ for integer ℓ≥0, it is at most C₁(1+ℓ)^(2j−1)/√n, by the linear prefactor and the fixed degree of T. Stirling's estimates and Taylor expansion of H₂ at d bound the Bin(n,1/2) mass at D₀ by C₂ 2^(−A_n)/√n. Moving left by ℓ multiplies that bound by at most q^ℓ for any fixed q between d/(1−d) and 1 and all sufficiently large n, by the ratio of successive binomial coefficients. Summing over ℓ gives

    E_{uniform X} [p_n(Z(X,yⁿ))]_+ ≤ C₃ 2^(−A_n)/n.

For each label, bound its encoder probability by one and integrate this inequality against its decoder law. Summing over labels now gives c/√n≤2^B C₃ 2^(−A_n)/n. This proves the lower bound, including for j=1.

**Upper bound: quantitative interior.** Fix δ with 0<δ<1/2−d and take ξ_n=ln(n+1)/√n. Retain the distance lattice points with

    Z≤r+ξ_n,       D≤floor[n(d+δ)].

Their leftmost Z is −(δ/σ)√n+O(1/√n). We claim that for some c₀>0 and large n, every degree-at-most-k real polynomial g of unit Euclidean coefficient norm nonnegative on the retained points has target expectation at least c₀ ξ_n.

If not, choose such g_n along a subsequence with target expectations bounded above by o(ξ_n), allowing also negative values. By coefficient compactness assume g_n→g with unit norm. Grid density on every compact part of (−∞,r] makes g nonnegative on that ray, and the limiting Gaussian expectation is nonpositive. The quadrature identity of Section 4 gives

    E g(G) = Σ_i w_i g(r_i) + a_{2j} E He_j(G)²,

where the r_i are the j roots and a_{2j} denotes the coefficient of z^(2j), taken as zero for k=2j−1. It must be nonnegative because of the left ray. Hence every term is zero. The j−1 strictly interior zeros have even multiplicity and the endpoint is also a zero. With degree at most 2j−1 and g not zero, this forces g(z)=c₄(r−z)T(z)² with c₄>0. In particular g′(r)<0.

For large n the derivative of g_n is bounded strictly below zero in a fixed neighborhood of r. A retained point at r+ξ_n−O(1/√n) then gives g_n(r)≥c₅ ξ_n. At each other fixed root g_n(r_i)≥−O(1/√n), by the bounded derivative and a nearby grid point. If k=2j, nonnegativity at the leftmost retained point implies a_{2j,n}≥−O(1/√n), since the lower-degree coefficients are bounded. The quadrature identity applied to g_n yields a Gaussian expectation at least c₆ ξ_n−O(1/√n). For bounded coefficients the target expectation differs by O(1/√n), a contradiction proving the claim.

For v(z)=(z,…,z^k), the convex hull of the retained v(z) consequently contains a ball of radius c₀ ξ_n about E_target v(Z): for each unit direction u apply the claim to u·v(z)−min_grid u·v, whose coefficient norm is at least one, after normalizing. Choose 2k+1 distinct fixed real points strictly below r and nearest retained grid representatives. We can assign each chosen representative a mass c₇ ξ_n, with c₇>0 sufficiently small, then match the residual normalized target moments exactly by a lottery on the retained grid because the displacement stays within this ball.

**List size.** At each distance use the uniform law on that shell around the input. By the falling-factorial argument of Section 4, the distance lottery gives every required marginal exactly. The conditional second moment of any centered unit direction F from Section 5 is a polynomial of degree at most 2k in Z; interpolation on the 2k+1 representatives and bounded target moments show that at least one representative has conditional second moment bounded below by a positive constant. Thus its overall second moment is Ω(ξ_n), enough for Section 5. Against the uniform reference, each retained shell has probability at least 2^[−A_n−O(log(n+1))]: the smallest distance is nd−rσ√n−O(log(n+1)), the largest is below n/2, and the central binomial coefficients increase over this range. Use Stirling's estimates again at the smallest distance. Since the constructed law is uniform within shells, its likelihood ratio against the reference is at most 2^[A_n+O(log(n+1))]. The list selection argument of Section 5 can now be applied to all inputs at once with this common reference, proving (7). □

## 8. What is being compared

The classical communication rate and dispersion of [channel simulation with common randomness and prescribed approximation error](https://arxiv.org/abs/2212.11666) are useful context. The task here is different: a fixed finite list, no shared tape, exact agreement on **every** small marginal, and no total-variation guarantee on the entire vector. In fact an exact full-vector simulation requirement can be much stronger. Orthogonal-array covering and polynomial bounds, including the use of quadrature, are related to the work discussed by [Boyvalenkov, Özbudak and Stoyanova](https://arxiv.org/abs/2605.03589). Our direct part requires input-dependent weights on a **single collection** of reproduction words, simultaneously for every input, and handles channels with unequal rows. The polynomial and quadrature tools themselves are classical. No priority claim is made.

Run **marginals_replay.py** for exact finite checks, using only the Python standard library. These check mechanisms and examples, not the asymptotic theorem itself:

* n=8, d=1/4. One list of all 128 even-parity eight-bit reproductions suffices for every input at k=2. Choose D in {0,2,4} with weights (3,10,3)/16 on even inputs or D in {1,3,5} with weights (9,6,1)/16 on odd inputs; choose an error set uniformly at that distance. The script checks 28,672 pair-pattern probabilities exactly. Errors on three specified positions are simultaneously one with probability 3/224 or 1/56 instead of 1/64; exact pairwise synthesis does not imply a third marginal.
* n=48, d=1/4. For k=3 a shell lottery fits D∈[9,16]. None fits D≥10, since (D−10)(D−15)² is nonnegative there but has target expectation −27/2. For k=4 no lottery fits D∈[9,45]: (D−9)(D−14)(D−15)(45−D) is nonnegative on these integers yet has target expectation −27/8. Allowing the rare far shell D=46 makes [9,46] feasible. Moving the other endpoint down by only one instead makes [8,21] feasible. The script gives exact positive weights and checks every required factorial moment. This is a statement about possible shell supports, not the least finite message width.
* Fifteen rational polynomial witnesses test caps on Z at moment orders 1,3,5,7,9 and three block lengths. Decimal proxies for Gaussian roots select test polynomials only; positivity uses exact binomial moments, not a claim about exact decimal roots. A three-symbol transfer lottery on a row of length 1,048,576 checks all nine ordered pair moments over 175 count vectors, including the five-by-five central interpolation grid.
