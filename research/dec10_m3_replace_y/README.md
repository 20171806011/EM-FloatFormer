# M3 moving triple: even replacing both observation fields cannot remove the log if the six X/Z fields stay

The old eight-field cache uses two anchors, two fields for each of two target coordinates X and Z, and two fields for the nuisance observation coordinate Y. We allow the **two Y fields to be removed entirely** and replaced by an arbitrary measurable encoding of the full source. A new message can mix arbitrarily many different old Y quotients and quantized remainders. If the six X/Z fields remain recoverable from the message, however, the optimal message count in this replacement class still contains the factor `[ln(1/ε)]^(1/6)`. No theorem here for replacing the six other fields or for the unrestricted code.

## Registered model and exact scope

Use the [published construction](https://github.com/20171806011/EM-FloatFormer/blob/445ce66016eee74120704d367249baee665eceb3/research/dec08_m3_triple/UPPER.md) for notation. Write L=ln 2, u=F(s)=s+exp(s), r=σ² and ε=r². The source has density at most a fixed M on (s,v,z)∈[0,L]²×[0,1]. There is no independence or positive lower density assumption on the source. The queries are t∈{0,σ,1}, target z−tu. For each revealed t, the decoder chooses a legal action a_t∈[0,1] from the whole message, then receives one fresh v−a_t s+σG, with standard Gaussian G independent of the source/protocol seed. Each query separately must have source/seed/noise MSE ≤r².

On each independent seed the old chart uses integer K≥1, h>0, d=1/(100K), Δ=h/d, H=4KΔ, T=16H, f=r/64, and `0<σ<d/2`, `0<c₀≤K³h≤C₀<∞` with fixed c₀,C₀. Seed-dependent parameters are allowed under these uniform conditions. In an anchor and a circular period of Dv, write

    u_A=1+I H, z_A=J H, s_A=F⁻¹(u_A), D=F'(s_A)∈[2,3]
    u'=u−u_A, z'=z−z_A, v'=Dv−k T
    X=u'−z', Y=v'−z', Z=z'
    g=(1−σ)Δ, b₁=(d−σ)Δ,
    L₁=floor(X/g), P=floor(Y/b₁), p=P mod K,
    W=floor(Z/Δ−σp), ℓ=L₁ mod K, w=W mod K.

A full message **must determine** I,J and the two quotients and two remainder bins for X,Z: `L₁//K, W//K, floor[(X−gL₁)/f], floor[(Z−Δ(W+σp))/f]`. Those are the six retained fields. Knowing the seed and full message need *not* determine either old Y field (`P//K`, `floor[(Y−b₁P)/(h/1536)]`). The replacement label may be any measurable function of (s,v,z) and the seed, and may also transform how the six recoverable fields are represented. Arbitrary different numbers of new labels in different old six-field keys are allowed. Count the actual alphabet N of all complete messages, not a tag count per old key and not expected length. This differs from the [arbitrary-refinement result at d3d2977](https://github.com/20171806011/EM-FloatFormer/commit/d3d29779c25919564745e6175ad31b8271d06589), which requires all eight old fields to remain recoverable.

**Theorem.** For any feasible such protocol, with constants uniform in its independent seeds, sufficiently small σ requires

    N ≥ c r⁻² [σ√ln(1/σ)]^(1/3)
      = c' ε^(-11/12) [ln(1/ε)]^(1/6).

If the permissible balance contains the published choices asymptotically, e.g. `48/2048³ ≤ K³h ≤ 96/2048³`, the upper bound of this order is achieved by using the two original Y fields as one replacement label; that code meets the MSE budget for all three queries. The lower bound is new: it permits genuine loss of the old Y fields and re-encoding across their cells. It also holds for the weaker requirement that just the two endpoint queries satisfy the error budget. It does not identify the optimum for any larger replacement class.

## 1. Common good set and the residual physical chart

For each fixed endpoint t=0,1, condition on the source and all independent encoder/reader randomness. Define its conditional risk using just its own fresh Gaussian read. Markov and union bound show that the states/seeds with both risks ≤16 r² have joint mass at least 7/8. Fix a seed and complete message. Thus its two actions and readers are fixed for all states in the set. Both means below are **counterfactual descriptors** of one state; no code is allowed to receive two reads to answer one query.

For a same-message pair with physical mean gap at most 2σx, x≥0, restricting the squared risks to radius σ/(1+x) around their midpoint yields combined risk ≥`c Q² exp(−x²/2)/(1+x)`, where Q is their target gap. This is the likelihood-window inequality proved in the [earlier Gaussian guard paper](https://github.com/20171806011/EM-FloatFormer/blob/6ecb23fd5d64bd3bc66d3d3a75842e73be3ee713/research/dec10_m3_eight_field_log_guard/README.md) and does not require a particular readout. In particular a mean gap ≤σ implies a target gap ≤A r for good pairs, with an absolute A. Identical means imply a risk sum at least Q²/2 directly, since the observation law and reader are identical.

For a fixed period k and exact residuals `e_x,e_z∈[0,f)` in their transmitted bins, the three hidden digits determine X and Z:

    X = x0 + gℓ + e_x,     Z = z0 + Δ(w+σp) + e_z.

`x0,z0` are fixed by the six fields. In contrast to the refinement proof, Y has **no known exact remainder** and is a free variable over the measurable label-dependent portions of

    {Y : floor(Y/b₁) mod K = p}
      = ⋃_{j ∈ ℤ} [ b₁(Kj+p), b₁(Kj+p)+b₁ ).

All other restrictions can only remove points from these bands. These are signed Euclidean quotients, also for Y<0. For fixed digits `u'=X+Z, z'=Z, v'=Y+Z`. Thus the **scaled, translated** mean for query t within this chart is

    y_t = D(v−a_t s) − kT + D a_t s_A
        = Y + Z − D a_t(s−s_A).

For fixed digits this is a slope-one translation of Y, not a linearization of F and not an assumption about the decoder. It lies in [−T,T] for all allowable digits and Y since 0≤v'<T, 0≤s−s_A≤H/2, D≤3 and T=16H. A gap in y_t is divided by D to obtain the physical Gaussian mean gap. Offsets can be different at each endpoint but are fixed once the digits, slice and message are fixed.

For any particular digit triple, the shear from (e_x,e_z,Y) to (u,z,Dv) has absolute determinant one. Converting to (s,v,z) contributes at most 1/4, so an upper density bound suffices. The original two anchors are fixed; at most `1+DL/T≤C/T` periods intersect the physical v range, using `T=6400 K² h≤6400C₀`. Integrate the good Y-length at fixed e_x,e_z,k over a rectangle of area f² and sum these periods. The result is a good-mass upper bound `C (r²/T) B_slice` if `B_slice` is a uniform bound on the **combined Y length over the latent triples** in each slice. Boundary clipping and arbitrary measurable replacement labels preserve this upper bound.

Two geometry facts are useful below.

- **Stripe length.** A real interval of width a meets at most `2+a/(K b₁)` stripes of a fixed p. Consecutive starts are exactly K b₁ apart; the starts that matter lie in an interval of width a+b₁. This applies to any translate of a Y slice and yields occupied length at most `2 b₁+a/K ≤2h+a/K`. It is a length bound on arbitrary measurable subsets, not a count of sampled points.
- **Target separation.** For fixed ex,ez,l, distinct (p,w) have z gap ≥σΔ. For equal w this follows from p being integer and distinct. If w differs, then `|w−w'+σ(p−p')|≥1−σ(K−1)>199/200>σ`. The t=1 target is instead `z−u=z_A−u_A−X`, with gaps g between successive ℓ, independently of p,w and Y.

## 2. Bound the good mass, uniformly over spacing

Put `S=σ√ln(1/σ)`. Constants below need not be uniform in c₀,C₀, but do not depend on h,K or the seed.

**Large spacing h≥S.** Then `Δ/σ≥c h^(2/3)/σ→∞`. In a fixed slice and ℓ, the images of good Y sets under the t=0 read-mean translations for distinct (p,w) are pairwise disjoint: any common mean would force combined risk at least (σΔ)²/2>32r². This uses equality of *conditional likelihood laws* for those source points, not a probability that continuous random reads tie. The image sets are measurable (translations), and additivity of Lebesgue measure bounds total good Y length for that ℓ by 2T. Sum ℓ to get `B_slice≤2K T`, hence good mass ≤`C r² K≤C' r² S^(−1/3)`.

**Intermediate spacing σ^(4/3)≤h<S.** In a fixed slice and ℓ, split the scaled means y_0 into intervals of width S. Since `T≥c h^(1/3)≥c σ^(4/9)`, their number is O(T/S). Each bin can contain good states of at most one (p,w). Were there two, their z gap would be at least σΔ and their physical mean gap at most S/D. The likelihood window has `x≤√ln(1/σ)/4`, so the risk lower bound divided by r² is at least

    c (Δ/σ)² σ^(1/32) / [1+√ln(1/σ)/4]
       ≥ c' σ^(−2/9+1/32) / [1+√ln(1/σ)/4] → ∞.

Here `Δ=100Kh≥c h^(2/3)≥c σ^(8/9)`. In such a bin, the single surviving stripe family carries length O(h+S/K). Multiplying by K choices of ℓ gives `B_slice≤C K(T/S)(h+S/K)`. The resulting good mass is `≤C r²(1+Kh/S)≤C' r² S^(−1/3)`. No remainder value or uniform-density assumption is needed.

**Tiny spacing h<σ^(4/3).** Do not fix ℓ in the slice. Split the two mean axes y_0 and y_1 jointly into boxes of side σ. Both means lie in [−T,T]. The balance and 200Kσ<1 give

    Δ≥100c₀/K²≥4,000,000c₀ r,    KΔ≥100c₀/K≥20,000c₀ σ.

Hence there are O((T/σ)²) joint boxes; `T/σ` is bounded below by a positive constant even at the smallest scales. Any two states in one good box have z and z−u gaps ≤A r by Gaussian testing at the respective endpoints. Thus ℓ occupies O(1+r/g)=O(1) possibilities. Also w spans at most `A r/Δ+1/200` regardless of differing p, so w has O(1) possibilities. For each fixed w, p has at most `1+A σ/Δ` possibilities using its spacing in z. For each resulting digit triple, the preimage of the t=0 read bin carries length O(h+σ/K); imposing the second read bin can only reduce it. Altogether

    B_slice ≤ C (T/σ)² (1+σ/Δ)(h+σ/K).

Finally, multiplying by `r²/T` and using T=64KΔ and Kh=Δ/100 gives

    good mass ≤ C r² (1+Δ/σ)(1+Kh/σ)
              ≤ C' r² (1+Δ/σ)²
              ≤ C'' r² (1+σ^(−1/9))²
               = o(r² S^(−1/3)),

because `Δ≤100 C₀^(1/3) h^(2/3)≤C σ^(8/9)`. Only the joint fixed-seed feasible geometry was used, not two observations per answer.

The common good mass bound holds in all three cases. Summing it over N complete messages and integrating seeds must cover ≥7/8 mass, proving the theorem.

## 3. A concrete rejected replacement

For example, drop both old Y fields and transmit only a pooled quotient `(P//K) mod M_y`. This is a genuine non-refinement when M_y is smaller than the number of old Y quotients. One can also let the replacement tag be any function with at most M_y labels per six-field key, not merely a residue. The six-field part has at most O(`H^(-2)(Δ/r)²`) = O(r⁻²/K²) possible keys at fixed h,K: the two X/Z quotients have bounded ranges and the two remainder fields have O(Δ/r) values here (`Δ≥c r`). Hence the total number is O(r⁻² M_y/K²).

- At published h comparable to S, feasibility forces `M_y≳K`. Compressing that coordinate to o(K) bins cannot preserve the three promised readouts.
- At h comparable to σ, the intermediate-case bound is stronger than the claimed optimum: `N≳r⁻²/(1+Kh/S)≳(r⁻²/K)√ln(1/σ)`. If one nevertheless insists on that spacing, a cap per key forces `M_y≳K√ln(1/σ)`. This is a necessary count, not an achievability claim for that h.

This narrows the design options. A genuine improvement must alter which physical X/Z information is retained, or depart from the registered geometry/balance. The general second-order term and separate graph converse are still open.

## Reproducibility and limits

Run `bash reproduce.sh` with Lean 4.36 and matching mathlib on `LEAN_PATH`. The file checks normalized mean algebra, exact-target separation, a translated disjoint-set **Lebesgue** measure budget, finite stripe/window lengths, and both counting products. The Python audit verifies exact rational stripe lengths and genuine non-refinement label crossings in finite charts; its inverse function is a rational surrogate used solely for verification. Source disintegration, Gaussian comparison and asymptotic assembly are written in the note, not an end-to-end Lean theorem. No experimental data, model calls or paid resources are used.
