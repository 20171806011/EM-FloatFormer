# Resetting a weak coherent bundle loses a factor in exposure efficiency

Two known nearby delays differ in endpoint phase slope by ω=2πLδ on a known two-bin span L. In each **paid** bundle, observe two calibrated complex components, both sharing one new independent unlogged uniform scalar phase. The phase resets independently for the next bundle. Each real noise component is independent N(0,σ²), and all fresh noise is independent across bundles. In units of σ², the two squared amplitudes are a,b≥0; e=a+b is that bundle's normalized exposure, counting the first/anchor tone as well as the partner. Divide the observed complex numbers by σ, so the base real variance is one. One hypothesis has relative endpoint angle θ_0, the other θ_1=θ_0+ω. No extra phase label is supplied. For adaptive controllers, the choice of a,b may depend on prior paid replies but not on the fresh phase or noise; total normalized exposure ≤S, every bundle has a hard cap e≤κ≤1/4, and each bundle still costs two samples/setup if those resources are charged separately. Squared amplitude is an exposure proxy, not joules. Setup, resets, ADC precision, phase monitoring, and clock availability are different resources.

## Exact likelihood and uniform weak-bundle information law

With g the four-real-dimensional standard Gaussian density, the law for θ has likelihood ratio
```
ℓ_θ(z) = exp(−e/2) I0(|〈m_θ,z〉|),    m_θ=(√a, √b exp(iθ)).
```
Here I0 is the circular average of exp(r cosφ); this formula follows directly by mixing the common scalar phase, not by assuming its value is measured. The Gaussian exponential expectation of products gives
```
E_g[ℓ_θ ℓ_ψ] = I0(|〈m_θ,m_ψ〉|).
```
Consequently the exact squared L²(g) distance is
```
2[I0(e) − I0(√(e²−4ab sin²(ω/2)))].
```
Expanding I0 via its positive even-power series shows this is
```
2ab sin²(ω/2) · [1+O(e²)].
```
Uniformly over splits and ω (with zero exactly when a=0, b=0, or the phase angles coincide), the KL and the negative logarithm of Hellinger affinity satisfy
```
D(P_0 || P_1) = ab sin²(ω/2) · [1+O(e)],
−log ∫√(dP_0 dP_1) = (ab/4) sin²(ω/2) · [1+O(e)].
```

Uniform remainder justification matters because the delay gap may tend to zero faster than e. Put A_i=|〈m_i,z〉|². Its difference for the two templates is at most 4√(ab)|sin(ω/2)|·|z_0 z_1|. For f(x)=I0(√x), its series implies f(x)≤exp(x/4) and f'(x)≤exp(x/4)/4. Thus |ℓ_0−ℓ_1|≤√(ab)|sin(ω/2)|·|z_0z_1| exp(e||z||²/4), and |ℓ_i−1|≤C e(1+||z||²) exp(e||z||²/4). Also ℓ_i≥exp(−e/2). The exact KL Taylor integral has integrand
```
g(ℓ_0−ℓ_1)² ∫_0^1 (1−t)/[(1−t)ℓ_1+tℓ_0] dt.
```
Its coefficient differs from 1/2 by at most C max_i|ℓ_i−1| under the stated lower floor. For 1 minus affinity the exact coefficient on g(ℓ_0−ℓ_1)² is 1/[2(√ℓ_0+√ℓ_1)²], likewise differs from 1/8 by at most C max_i|ℓ_i−1|. The resulting integrable moment bound uses exp(3e||z||²/4), with 3e/4≤3/16<1/2. Both remainders are O(e ab sin²(ω/2)), preserving the tiny-angle factor. Taking the logarithm of affinity does not change the stated leading term. In particular a singleton or forgotten anchor under independent uniform reset has exactly zero delay information, not merely a small first-order term.

## Optimal leading allocation, including the adaptive lower

The log likelihood chain rule for a controller choosing subsequent bundles gives total KL at most
```
(1+O(κ)) sin²(ω/2) · E_0[Σ_i a_i b_i]
 ≤ (1+O(κ)) sin²(ω/2) · [q κ²+r²]/4,
q=floor(S/κ),   r=S−qκ.
```
This is a pathwise resource inequality inside the expectation. Equal split maximizes a_i b_i for a fixed e_i; transferring mass from a smaller not-full bundle to a larger one increases the sum of squares until all used bundles but at most one are full. With a hard bundle-count cap also impose S≤(maximum bundles)κ, replacing S by the lesser usable total as needed. A hard total cap by itself does not force weak bundles. The allocation expression is an upper on information even with adaptive energies; it is the leading exact KL and affinity coefficient for fixed allocations, not an exact all-SNR adaptive optimum.

For the fixed independent experiment the affinity multiplies. With equal priors, the likelihood rule achieves average error at most half the product affinity. Moreover let the tilted density in bundle i be sqrt(p_i q_i)/A_i for its affinity A_i. Then the exact equal-prior error is the product A_i divided by two times E_tilt exp(−|Σ_i log(p_i/q_i)|/2). After centering the two hypothesis angles, complex conjugation swaps the laws, so each tilted log ratio has mean zero; variance is finite by the Gaussian carrier. Jensen bounds this final factor below by exp(−sqrt(Σ_i Var_tilt)/2). Thus for repetitions of any fixed bundle the asymptotic error exponent is exactly −log A_i per repetition. The likelihood rule's two hypothesis errors agree by the same symmetry (randomize at ties), so the equal-prior rate is also a minimax rate here. Maximum weak-leading fixed exponent is attained by balanced, full bundles then at most one remainder, assuming negligible extra constraints on bundle count. No leading-constant claim for fully adaptive testing is needed to get the separation.

For both errors bounded by ε in (0,1/4], binary data processing applied to the adaptive KL yields the lower exposure order
```
S ≥ c log(1/ε) / [κ sin²(ω/2)].
```
For sufficiently weak fixed cap κ, equal split full-energy bundles and the fixed likelihood rule give the matching upper order (up to the final bundle rounding) wherever sin(ω/2) is nonzero. An interpretable readout is the signed imaginary cross-product of the two endpoints after rotating by the midpoint of the candidate angles: its exact mean is ±√(ab) sin(ω/2), and variance 2+e (two linear noise terms and independent circular noise-product variance 2). For many equal weak bundles these variables are independent and have uniformly bounded third moments, so the sum also realizes a nontrivial local test at this quadratic bundle-energy scale; for exponentially small error the affinity test already supplies the claimed bound. None of these strategies assumes an accurate separately measured phase inside a weak bundle.

## Coherent comparison and what actually pays for the improvement

In R77, if multiple equally capped shots remain in **one common frame**, sum their calibrated contributions separately at each endpoint using Gaussian sufficient statistics. The coherent means then have amplitudes given by the square roots of total endpoint exposure; no shot need exceed the per-acquisition κ cap. In the same local-delay regime its exposure for small error is Θ(log(1/ε)/sin²(ω/4)), hence Θ(log(1/ε)/sin²(ω/2)) as ω→0. Therefore an independent reset after every weak bundle incurs an exposure penalty Θ(1/κ) relative to retaining coherence, under these paired contracts. Information is quadratic in weak bundle exposure rather than linear in coherently accumulated exposure. This is a mathematical resource separation, not a claim that a real sensor can preserve phase for free.

If κ is removed and the entire budget can be placed in one coherent endpoint bundle, a single unknown uniform phase is already the invariant fixed-design setting and there is no compulsory reset penalty. If a legal independent per-bundle phase reference is available, its signal/exposure and information must be added; an external label with a different law changes the experiment. Merely postprocessing the weak anchor already in the bundle cannot bypass the proved likelihood bound. A per-bundle κ cap including all such measured tones is what prevents buying strong phase calibration within each weak bundle. No physical exposure, calibration instrument or RF setup is proposed or tested.

Run `python audit.py` for finite deterministic numerical quadrature of KL ratios (including very small phase gaps), the exact carrier-gap series expression checked numerically, zero-partner control, and a finite sum-of-squares allocation example. These quadratures are illustrations; the uniform error estimates above are analytic. No physical I/Q, device, training, native host or external action was used.
