# M3 moving triple: arbitrary tags cannot rescue the eight-field cache

The [previous guard theorem](https://github.com/20171806011/EM-FloatFormer/blob/6ecb23fd5d64bd3bc66d3d3a75842e73be3ee713/research/dec10_m3_eight_field_log_guard/README.md) proved that changing only the decoder cannot remove the Gaussian logarithm. Could one shrink the raw spacing, append a clever branch label, and keep a net saving in the number of messages? **No.** Even an arbitrary measurable refinement of the eight fields, with no limit or structural constraint on the extra tag itself, cannot remove the positive `log^(1/6)` factor once one counts **all complete transmitted messages**. This conclusion does not apply to an encoder that discards information from the eight fields, so that one complete message may mix distinct old messages.

## Model and result

Let L=ln 2, F(s)=s+exp(s), u=F(s), r=σ² and ε=r². The source (s,v,z) on [0,L]²×[0,1] has a Lebesgue density bounded above by a constant M independent of σ. No positive density lower bound, product structure, or global uniform law is needed. The decoder answers one of the late queries {0,σ,1}, using a single observation v−as+σG; a∈[0,1] is chosen after seeing the entire message and query but before that observation. Gaussian noise G is standard normal, independent of the source and all other random seeds. Each fixed query's loss budget is E[(estimate−(z−tu))²]≤r².

At a realized seed, the unrefined cache is the [published deterministic eight-field map](https://github.com/20171806011/EM-FloatFormer/blob/445ce66016eee74120704d367249baee665eceb3/research/dec08_m3_triple/UPPER.md) with d=1/(100K), Δ=h/d, H=4KΔ, T=16H, f=r/64, b=h/1536. Require integer K≥1, constants 0<c₀≤K³h≤C₀<∞, and 0<σ<d/2. The permissible interval for K³h is fixed. An arbitrary refinement can add information about any source coordinate, choose different refinements in different raw cells, and assign variable numbers of tag values; equivalently a complete message determines one old message at the given seed. It need not concatenate literal fields if they remain recoverable without an observation. Distinct tags never share cost by fiat: N is the full alphabet size (finite, as in the original model), not the number of extra tag values. The readout and action can both change and are arbitrary within the contract. One may mix encoders with independent seeds, including seed-dependent K,h, if the balance, action restrictions, recovery of old fields, and alphabet bound hold at each seed. Fixing all seeds leaves only fresh measurement noise.

**Theorem.** For every sufficiently small σ and every such feasible refinement,

    N ≥ c r^(-2) [σ √ln(1/σ)]^(1/3)
      = c' ε^(-11/12) [ln(1/ε)]^(1/6).

Constants depend only on c₀,C₀,M and fixed physical support. If the permissible balance contains the original parameter choice asymptotically (e.g. 48/2048³≤K³h≤96/2048³), the eight-field construction itself attains the same order. Thus no subdivision of its messages alone improves the order. This does not give a necessary h for a refinement, since a small h plus many messages may be feasible. The non-refinement setting remains unrestricted.

## 1. Start with individual good source states, not paired thick boxes

Use the fixed query t=0. Include all independent encoder/reader randomness in the auxiliary seed, and integrate observation noise at fixed source and seed to define R(x). The total t=0 budget is E[R]≤r². The set with R(x)≤8r² therefore has joint mass at least 7/8. Fix a seed and a complete message, so the original fields, action a and readout are all fixed. We will bound the good mass in this message, uniformly in the seed. The method does **not** assume any translated cylinder stays inside the same arbitrary tag; the tag can remove every such regular pattern of positive volume.

Here are two consequences of Gaussian testing for two good source states in that same message, with target difference Q and mean gap ≤2σx, x≥0. On the interval of radius σ/(1+x) about their mean midpoint, each normal likelihood is at least exp(−(x²+3)/2)/(σ√(2π)). At any common output the sum of the two squared errors is at least Q²/2; thus the sum of the two conditional risks is at least c Q² exp(−x²/2)/(1+x), for a fixed c>0. In particular:

1. if the readings' means differ by at most σ, the z values differ by at most A r for an absolute A;
2. any pair for which this lower risk bound exceeds 16 r² cannot both be good.

Unlike the preceding non-refinement guard theorem, the testing inequality is only used to bound **occupancy in each fixed continuous slice**. No source mass for individual pairs is needed.

## 2. Slice by exact remainders inside one complete message

The old anchor fields fix u_A, z_A and then D=F'(F⁻¹(u_A))∈[2,3]. In period k of Dv put u'=u−u_A, z'=z−z_A, v'=Dv−kT. With X=u'−z', Y=v'−z', Z=z', the fields specify three quotient groups and three fine/coarse quantization intervals. The three latent digits ℓ,p,w belong to {0,…,K−1}. Let E=(e_x,e_y,e_z)∈[0,f)×[0,b)×[0,f) be the **exact** offsets inside those stored intervals, which are not known to the decoder. In this proof hold E and k fixed. For constants `u0,v0,z0` from the eight fields, and candidate digits, then

    u' = u0 + e_x+e_z + Δ[(1−σ)ℓ+σp+w]
    v' = v0 + e_y+e_z + Δ(w+dp)
    z' = z0 + e_z     + Δ(w+σp).

Physical support, terminal anchors/periods, the arbitrary tag, and goodness can all delete arbitrary candidates here without invalidating any of the identities. There is at most one physical state per such candidate. For each digit triple and each period, the `E→(u,z,Dv)` map is affine with absolute determinant one (or equivalently a translation followed by the fixed triangular shear). Converting to (s,v,z) contributes `1/[D F'(s)]≤1/4`. Thus if at most M_* digit triples are admissible and good in every E slice, Fubini bounds good source mass by

    C M_* f²b (1+DL/T) ≤ C' r² M_* / K².                 (1)

For the last step `T=64KΔ=6400K²h≤6400C₀` and `f²b/T=r²/(40265318400 K²)`. An endpoint clipping can only shrink volume; a complete message cannot repeat across distinct u,z anchors because both indices are already transmitted. The conditioning and upper density bound are used only to bound the resulting source measure, not to assume factors or distribution of remainders. Measurability of the added tags and readout ensures the Fubini restrictions are measurable.

## 3. Three spacing regimes

Write `ell0=ln(1/σ)` and `S=σ√ell0` (S is a spacing scale, not the source coordinate s).

### Large spacing: h ≥ S

Simply `M_*≤K³`. Since `K³h≤C₀`, (1) bounds good mass by `C r² K ≤ C' r² S^(-1/3)`. Arbitrary tags can only decrease this mass.

### Intermediate spacing: σ^(5/4) ≤ h < S

For fixed (ℓ,w) in a slice, increasing p by k>0 shifts both u and z by kσΔ and Dv by kh. Because F'≥2 and σ<d/2, the physical shifts satisfy `0≤ds≤kσΔ/2 < kh/4 ≤ dv=kh/D`. Thus every allowed action has mean gap at most kh/D in these two actual states. This holds even if the new label made the decoder use an action different from the published one. If kh≤S, use the Gaussian window with `x=kh/(2Dσ)≤√ell0/4`. The target difference is at least σΔ. The ratio of the lower bound on total risk to r² is at least

    c (Δ/σ)² σ^(1/32) / (1+√ell0/4).

Here `Δ=100Kh≥100 c₀^(1/3) h^(2/3)≥c σ^(5/6)`. The ratio diverges at least as `c σ^(-1/3+1/32)/(1+√ell0/4)`. Thus for small σ two good p digits must differ by more than S/h. Dividing {0,…,K−1} into consecutive blocks of length `floor(S/h)+1` gives at most `1+Kh/S` good p for a fixed (ℓ,w), regardless of tag pattern. Hence `M_*≤K²(1+Kh/S)`. Formula (1) bounds good mass by `C r²(1+Kh/S) ≤ C' r² S^(-1/3)`, using `Kh≤C₀^(1/3)h^(2/3)≤C₀^(1/3)S^(2/3)`.

### Tiny spacing: h < σ^(5/4)

The intermediate estimate is not assumed when `σΔ` is tiny. Instead hold only ℓ fixed (besides same message, period and exact remainders). Across all (p,w), nominal u and Dv each span at most 2KΔ (use d≤1 and σ≤1), so physical s and v each span ≤KΔ. Every legal mean v−as spans ≤2KΔ. It occupies at most `C(1+KΔ/σ)` half-open bins of width σ. In any occupied bin all good z values lie within an interval of length A r by the same-bin Gaussian inequality. Since `z=z0+e_z+Δ(w+σp)`, and `σp<1/200`, the integer w values span at most `A r/Δ +1/200`. There are O(1) choices for w, because the balance and action gap give

    Δ ≥ 100 c₀/K² ≥ 4,000,000 c₀ r,
    KΔ ≥ 100 c₀/K ≥ 20,000 c₀ σ.

For each fixed w in that bin the p values span at most `A r/(σΔ)=Aσ/Δ`, giving O(1+σ/Δ) choices. This counts arbitrary subsets, not just contiguous digits. For a given ℓ, combining bins bounds the number of pairs by

    C(1+KΔ/σ)(1+σ/Δ) ≤ C' K(1+Δ/σ),

using `σ/Δ≤K/(20000c₀)` and `K≥1`. It follows that `M_*≤C' K²(1+Δ/σ)` and (1) bounds good mass by `C r²(1+Δ/σ)`. Now `Δ=100Kh≤100 C₀^(1/3)h^(2/3)≤Cσ^(5/6)`, so the bound is `C r²(1+σ^(-1/6))=o(r² S^(-1/3))`.

Summing the common bound `C r² S^(-1/3)` over N complete messages and then integrating the seed dominates the retained mass 7/8. Rearrangement gives the claim. The previous [pointwise achievability](https://github.com/20171806011/EM-FloatFormer/blob/445ce66016eee74120704d367249baee665eceb3/research/dec08_m3_triple/UPPER.md) with h=96σ√(8 ln(1/r)) meets the present average risk budget and balance; its count already includes all messages. The theorem therefore excludes both periodic small branch tags and arbitrary variable-size message subdivisions as a route to a net logarithmic saving.

## What now needs to change

To beat this obstruction one must leave the refinement class: e.g. reorganize bins across the old eight fields, replace a stored coordinate, or change the digit geometry or the scaling balance. This proof does not select which of those works. In particular it does not settle the unrestricted second-order term, the separate cubic incidence graph's logarithmic slack, or change the already-established leading exponent.

## Reproduce

Run `bash reproduce.sh` with Lean 4.36 and matching Mathlib visible on `LEAN_PATH`. The Lean file verifies exact digit algebra and uniform geometric constants, separation/cardinality and small-spacing packing algebra, the Gaussian window exponent inequality and cell volume scaling. The previous kernel-checked testing window inequality is cited in the written proof, not duplicated as a declaration. The continuous chart-change/Fubini, Markov step, Gaussian probability and assembly across the asymptotic regimes are written mathematics, not an end-to-end formal theorem. The Python audit uses only exact fractions and a labeled rational inverse-curve surrogate; it does not simulate Gaussian risk or prove the asymptotic claim.
