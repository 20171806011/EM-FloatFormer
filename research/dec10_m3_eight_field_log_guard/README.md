# M3 moving triple: the published eight-field cache needs its Gaussian spacing

For the three late queries `{0,σ,1}`, the published leading exponent is 11/12. Is the **positive** logarithmic factor in the known upper bound just an artifact of using a hard nearest-center decoder? **No for the published eight-field encoder family:** even an optimal nonlinear reader, allowed to change its sensing action, cannot remove that logarithm without changing the cache or its digit scaling. No claim about the unrestricted optimum or the negative logarithm in its converse.

## Pinned baseline, family and risk

The [eight-field code at 445ce660](https://github.com/20171806011/EM-FloatFormer/blob/445ce66016eee74120704d367249baee665eceb3/research/dec08_m3_triple/UPPER.md) is on branch `research/dec08-m3-closure`; `research/dec08_m3_triple` names the directory. [The later curvature-scale theorem](https://github.com/20171806011/EM-FloatFormer/blob/5129008db472c70e5fee25abd5e88e57761293dd/research/dec09_m3_moving_query_audit/README.md) retains this guard. [A different phase-slip obstruction](https://github.com/20171806011/EM-FloatFormer/blob/33503afc1202adba98307ec432b0308b84bf76ee/research/dec09_m3_phase_slip_obstruction/README.md) concerns growing query grids and rectangular wraps.

Write L=ln 2, F(s)=s+exp(s), u=F(s), r=σ² and ε=r². Choose the specific legal source **uniform in (u,z,v)** on [1,2+L]×[0,1]×[0,L]; its (s,v,z) density is proportional to F'(s)∈[2,3]. A positive upper and lower density on this box in these coordinates gives the same order bounds. An arbitrary bounded density that avoids the witnesses is **not** covered by this converse. Noise G is independent standard Gaussian. Before t is known the encoder commits its complete message; afterwards any action a(m,t)∈[0,1] is allowed, and an arbitrary measurable readout estimates z−tu from that message and exactly one reading v−as+σG. Allow independent shared/private reader randomness by conditioning on its seed; a lower bound uniform in the reader still averages. The encoder and its parameters here are deterministic. The per-query budget is source-and-noise average squared error ≤r²; only the fixed query t=0 is needed in the converse.

Set h=dΔ (in the scaled coordinates Dv); h is **not** the standard deviation of the physical read. As σ→0 take h→0, integer K→∞ with two fixed constants 0<c₀≤K³h≤C₀<∞, d=1/(100K), and 0<σ<d/2. Keep **all** other choices fixed at the published values:
- Δ=h/d, H=4KΔ, T=16H, b=h/1536, f=r/64, g=(1−σ)Δ, b₁=(d−σ)Δ.
- The two explicit anchors u_A=1+H floor((u−1)/H), z_A=H floor(z/H), and D=F'(F⁻¹(u_A)). Local coordinates are u'=u−u_A, z'=z−z_A, v'=(Dv) mod T; X=u'−z', Y=v'−z', Z=z'.
- Take L₁=floor(X/g), P=floor(Y/b₁), p=P mod K, W=floor(Z/Δ−σp); let ℓ=L₁ mod K, w=W mod K. The message transmits the two anchor indices, the three Euclidean quotients of L₁,P,W by K, and floor quantizations of X−gL₁, Y−b₁P, Z−Δ(W+σp) by f,b,f. **None of ℓ,p,w is transmitted.** We do not allow a new joint relabeling or pruning of states, changed fine/coarse meshes, additional flags, or message-dependent scales. Arbitrary postprocessing of a fixed message cannot beat the testing lower bound.
- This balance K³h≈1 matches the floor K=floor(B^(−1/3)/2048), h=96B in the original. For the achievability assertion take any fixed comparability range containing the original asymptotic scale, e.g. 48/2048³ ≤ K³h ≤ 96/2048³ for eventual scales. The necessity proof works for any fixed positive c₀,C₀. Constants in bounds may depend on this range.

**Theorem.** For this source, every sequence of feasible encoders in that family satisfies

    liminf h/[σ √ln(1/σ)] ≥ 4√3 .

This is a necessary leading constant in the sensor-unit spacing h, **not** a sharp achievability claim for that constant. Moreover, the smallest alphabet order achieved by a feasible sequence of this family (with a range containing the baseline) is

    Θ(r⁻² σ^(1/3) [ln(1/σ)]^(1/6))
      = Θ(ε^(−11/12) [ln(1/ε)]^(1/6)).

## 1. Persistent aliases occupy positive mass

Fix 2<D₀<3. Choose a fixed closed u-interval of positive length strictly inside the physical support where F'(F⁻¹(u))>D₀, with a positive margin. Take full u-anchors inside it, full z-anchors inside [0,1], and full periods of V=Dv inside [0,DL]. For small h these restrictions have mass bounded below: H=400K²h→0, T=16H→0, the slope is fixed on each u-anchor and 2≤D≤3. In particular every chosen anchor has D≥D₀. Below, retaining a fixed part of each such rectangle gives mass c(D₀)>0 independent of σ; it need not be uniform as D₀ increases to 3.

**Fine-digit pair.** Move in the *physical chart* (u,z,Dv) by (q,q,h), q=σΔ. Use u',z'<H−q and v'<T−h, and retain only p≠K−1. Thus anchors, period and D stay fixed. Exactly X stays put, Y goes to Y+b₁, P to P+1, and its hidden digit to p+1 with quotient unchanged, even for signed negative P. Z/Δ−σp is invariant. All three transmitted residuals are unchanged, so all eight fields are identical. The target z differs by exactly q. This is not merely a nominal-center coincidence.

For fixed u',z', within one V-period, the set p=K−1 has length at most T/K+2b₁: the scalar Y shifts linearly, and the bad residues are single stripes of width b₁ repeated every K b₁. At most two partial stripes beyond the full-period contribution are needed, independent of signed offset. The excluded fractions thus cost ≤2q/H+h/T+1/K+2b₁/T=o(1), since q/H=σ/(4K), h/T=d/(64K), b₁≤h. This yields positive lower mass (in fact relative mass →1 on the chosen full tiles). Each source translation is injective and preserves chart volume: tile and period indices are preserved, and D is fixed on each tile. Its image may overlap its domain; each point is charged at most twice when the two risks are added. For any seed after t=0, the two states have the same message and hence the same action. Their physical shifts are Δv=h/D and 0≤Δs≤q/2<h/4≤h/D. Thus |Δ(v−as)|≤h/D≤h/D₀ for every legal action. Wrapping the reader's observation is *not* assumed.

**Coarse-digit pair (rules out tiny spacing).** Take j=min(floor(K/4), max(1,floor(σ/Δ))) and Q=jΔ. Translate (u,z,Dv) by (Q,Q,Q). Require u'<H−Q, v'<T−Q, and take the phase of z' modulo KΔ inside [KΔ/8,KΔ/2). This phase has fraction 3/8 in *each* full z-anchor since H=4KΔ. Because 0≤σp<1/200, for large K this gives 0≤w≤K/2, no crossing of a K-digit boundary on adding j, and no z-anchor crossing. The u and v guards retain fractions at least 15/16 and 255/256 as Q≤KΔ/4. X,Y and P stay put; W increases by exactly j, w→w+j, and all stored residuals and quotients are unchanged. Both positive coordinate shifts Δs, Δv are ≤Q/2 (F'≥2 and D≥2). Thus |Δ(v−as)|≤Q/2 for every action, while Δz=Q. The same injectivity and constant-mass argument applies. Neither pair claims that a single arbitrary cell has a prescribed share of the source.

## 2. From source pairs to a one-query Gaussian converse

For two means at distance ≤2σx, integrate their squared-error densities on the interval of radius σ/(1+x) around their midpoint. Each Gaussian density there is at least

    [1/(σ√(2π))] exp[−(x+1/(1+x))²/2]
      ≥ [1/(σ√(2π))] exp[−(x²+3)/2],   x≥0.

For targets differing by Q, the two squared errors for any common output have sum ≥Q²/2. Integrating gives pair-risk sum ≥c Q² exp(−x²/2)/(1+x). This is also valid for randomized estimators, or for clipped estimators without loss. On any paired domain S above, integrate the inequality over S and charge its image: for the uniform law, 2 E[R] ≥ ∫_S (R(y)+R(φy)) dμ(y). Upper/lower density comparisons incur only a constant for the stated extensions. There is no division by K or by the number of queries. In particular the fine pair satisfies

    R₀ ≥ c(D₀)(σΔ)² exp[−h²/(8D₀²σ²)] / [1+h/(2D₀σ)].        (1)

First exclude h/σ bounded along a feasible subsequence. If Δ/σ→∞ on a further subsequence, (1) exceeds r²=σ⁴ by an unbounded factor. Otherwise pass to a further subsequence with Δ≤Cσ. From K³h≥c₀ and σ<1/(200K), KΔ=100K²h≥100c₀/K≥20000c₀σ. The chosen j therefore satisfies cσ≤Q≤C'σ with scale-independent constants: if capped at floor(K/4), Q≥KΔ/8 for K large; if not capped, either Δ≥σ/2 or floor(σ/Δ)Δ≥σ/2. The upper bound follows from j≤max(1,floor(σ/Δ)). The coarse pair has bounded normalized Gaussian mean gap and yields R₀≥c'σ², impossible. Thus h/σ→∞ for feasible sequences.

It remains to test a subsequence on which h/(σ√ln(1/σ)) is bounded (otherwise there is nothing to prove). Write l=ln(1/σ), λ=h/σ. Now 1≤λ≤C√l and ln K/l→1/3 by K³h≈1. Divide (1) by σ⁴ and use Δ/σ=100Kλ. Feasibility forces

    λ²/(8D₀²) ≥ 2 ln K + 2 ln λ − ln(1+λ/(2D₀)) − O_D₀(1).

All logarithms except 2 ln K are o(l). Hence liminf λ²/l≥16D₀²/3. Each D₀<3 arbitrarily close to 3 is valid, with the limit in σ taken first. This gives the announced 4√3. Gaussian integrals here are with respect to *actual* physical read noise, not artificial integer jitter.

## 3. From spacing to a matching alphabet order

A complete message pins the two anchors, three quotients and three fine/coarse indices. For each of ≤K³ latent digit triples (ℓ,p,w), the allowed (X,Y,Z) set in each period is contained in one axis box of side lengths f,b,f. The shear (X,Y,Z)↔(u',v',z') has unit absolute determinant. Conversion from Dv to physical v contributes 1/D. There are at most 1+DL/T=O(1/T) intersecting physical v-periods for small h, counting the clipped terminal one. A partially clipped box or anchor can only decrease its volume. So one actual message has mass ≤C K³f²b/T = C' K r², independent of the number of u,z anchors in the design. Covering probability one yields N≥c r⁻²/K ≥ c' r⁻² h^(1/3). The spacing converse supplies the asserted log. For the reverse bound use the published encoder and its original actions/decoder, h=96σ√(8 ln(1/r)): its risk guarantee is pointwise in the source, hence satisfies our weaker uniform-law average contract, and its message count has the stated order. We do **not** reverse an upper bound on cardinality to infer this lower bound.

## Scope and reproducibility

The result isolates an encoder-level bottleneck. More clever likelihood decoding, changing which single allowed action is taken, or making the hard-tail proof less wasteful cannot remove the log order for these eight fields at this parameter balance. The exact optimal leading constant in h, alternative caches, other balances, arbitrary source supports, random mixtures of encoders with redistributed budgets, growing question banks, and the unrestricted second-order optimal code length remain open here.

`verify.py` uses only the Python standard library. It compares the literal eight signed-floor fields under both translations at rational interior points, including negative P; intentional carries are negative controls. In the first u-anchor D=2 is the actual anchor slope. These checks do not simulate Gaussian MSE. `AdjacentAlias.lean` checks the floor/residue and shift identities, testing inequalities and integration on a common likelihood window, the Gaussian exponent estimates, the last coefficient algebra and the cell-volume identity. The positive continuous volume of the guarded source set, the source change of variables and image multiplicity, identification of the real Gaussian likelihood in that window, and the asymptotic limit/whole theorem above are written mathematics, **not** claimed as an end-to-end Lean theorem. Kernel and independent `leanchecker` logs are provided. No model inference, acquisition or external data.

With Lean 4.36 and matching mathlib on `LEAN_PATH`, from this directory: `bash reproduce.sh`. See the separate coverage file for the full declaration list.
