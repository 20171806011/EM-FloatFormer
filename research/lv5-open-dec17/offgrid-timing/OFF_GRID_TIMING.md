# A known pilot can be locally precise and globally ambiguous

In a finite-bin Fourier envelope, let k range over a finite subset of integer frequencies. Delay t is continuous modulo the base period (normalized to one turn), not constrained to grid k/D. An independently certified pilot observation at bin k has known *effective* nonzero complex value p_k before receiver nuisance, including its transfer response as far as the pilot calibration actually certifies it. Available pilot reads give
```
y_k = exp(iφ) exp(2π i k t) p_k + w_k,       ||w||₂≤ν,
```
where φ is unknown scalar phase and the vector comprises only the paid, stated pilot bins. A known transmitted symbol alone, through an unknown per-bin complex response, is not a known effective pilot. No unknown payload bin is treated as an extra pilot; no timing bits or extra reads are assumed free. The bounded model is synthetic. There are no waveform acquisitions, RF or host tests.

## Necessary and sufficient timing precision certificate

Write a_k=|p_k|², W=Σ_k a_k, and
```
L(h) = sqrt(2W − 2 |Σ_k a_k exp(2π i k h)|).
```
Equivalently L is the Euclidean distance between two noiseless delay tickets separated by h, minimized over their scalar phase difference. Equality L(h)=0 holds exactly when every phase difference (k−k0)h is an integer. For at least two distinct pilot bins, g=gcd_{k}(k−k0) gives alias period P=1/g on the unit circle. One pilot alone leaves every delay ambiguous. The distance threshold compares all raw **pilot** tickets: two delays can produce the same measured pilot vector iff L(h)≤2ν. Necessity is the triangle inequality after choosing the phases; sufficiency uses a norm-minimizing scalar alignment and the midpoint of the two complete pilot vectors. This does not assume the nuisance phases are revealed.

Use circular distance modulo P as the legitimate error measure. For any 0<ε<P/6, worst-case deterministic delay error ≤ε from this ticket is achievable if and only if
```
every h with circular distance >2ε has L(h)>2ν.
```
If it fails, two delays more than 2ε apart share a ticket and no proposed estimate can serve both. For sufficiency, given y form the compatible delay set F_y of all t with profiled distance ≤ν, and pick one point as origin. Every other point has a representative in [−2ε,2ε] relative to it. The interval between extreme representatives has length at most 4ε<P−2ε; if greater than 2ε, the two extremes would exceed 2ε even by circular distance, a contradiction. The interval midpoint therefore works. Compactness ensures extremes; an empty set is a model/quality rejection and not evidence of a measured lag. Absolute lag over the original unit period remains unidentifiable when g>1, even with perfect pilot precision, absent a separate marker selecting the alias branch.

## Why local accuracy does not settle global ambiguity

Fix odd q≥3 with equal effective pilot weights and indices K={0,q,q+2}. The gcd is one. For local |h|≤1/[4(q+2)], L(h)=Θ(q|h|) by bounding the phase slope above and the anchor-to-q-bin difference below. Nevertheless
```
h_q=(q−1)/(2q),      q h_q = integer,
(q+2) h_q = integer − 1/q,
L(h_q) = sqrt(6 − 2 sqrt(5+4cos(2π/q))) ≤ 2 sin(π/q).
```
Thus even delays near one-half turn can collapse at raw pilot noise of order 1/q. Taking t and t+h_q whose measured tickets coincide prevents any accurate named-lag task that separates them, even if the output descriptor has unlimited bits.

The scale is sharp for far delays in this family. Generally
```
L(h)² ≥ (4/W) Σ_{i<j} a_i a_j sin²(π(k_i−k_j)h).
```
This follows by expanding W²−|Σw exp|² and using W+|Σw exp|≤2W. Put n_j=k_j−k0 and choose Bézout coefficients b_j with Σ b_j n_j=g. Using |sin πx|≥2||x||_T and the circular triangle inequality gives, for positive minimum weight a_min,
```
L(h) ≥ [4 sqrt(a_0 a_min)/(sqrt(W) Σ|b_j|)] ||g h||_T.
```
For {0,q,q+2}, coefficients (−(q+3)/2,(q+1)/2) have ℓ1 norm q+2. With h at circular distance at least 1/4 the bound gives Ω(1/q), matching the exhibited near alias's order. An extra independently calibrated measurement at bin 1 instead gives a fixed lower bound ≥1/2 on the same far region (use the bin-0/bin-1 term with W=4) despite large q. That is one genuinely new charged observation, not extra representation bits for an unchanged pilot ticket. The comparison is about well-observed spectral differences, not about declaring a different grid resolution to be a new measurement.

## Finite comparator and independent charge accounting

If raw complex ADC uses coordinate step q_adc on p observed bins, the vector error from rounding bounded components is at most q_adc√(2p)/2, added to ν; clipping or saturation is not covered. Use known effective p and exact grid angles to evaluate
```
R_y(t)² = ||y||² + W − 2 |Σ_k conjugate(y_k) p_k exp(2π i k t)|.
```
This is the profiled raw residual, not just an observed pilot phase guessed from one component. After factoring k0 into the nuisance phase, the map is Lipschitz in t with constant A=2πsqrt(Σ a_k(k−k0)²), hence R_y is A-Lipschitz. A finite implementation samples a uniform grid of step h on the alias period, with residual computation error ≤ζ. Include every grid point with computed residual ≤ν+Ah/2+ζ, then extend each by h/2 on both sides. This finite union contains the true delay and every included delay has actual residual ≤ν+Ah+2ζ. If the exact criterion at tolerance ε0 holds with inflated noise ν+Ah+2ζ, the whole finite union fits in an arc of length ≤2ε0, whose midpoint can be encoded on a uniform timing grid of step h_out for total error ≤ε0+h_out/2. This requires approximately log₂(P/h_out) delivered bits, separate from the p pilot samples and from ADC quantization. Even with a known exact t, any independent timing description below the circle-covering count ceil(P/(2ε)) cannot guarantee error ε on all t. The numerical audit evaluates residuals with an explicit tolerance; the inequalities, not floating-point equality, certify the finite scheme.

For a named relative lag an independently timed reference adds its own interval uncertainty unless the protocol directly observes relative timing. Sum radius bounds for the two independently timed packets; a lag-bin decision is certified only when the combined bound is strictly below the independently declared distance to a bin boundary. This is different from an invariant late score. For a slope-invariant task one may instead use max_t |〈r,T_t x〉|; independent common phases and delays of the two packets cancel by optimizing over the continuous delay. If k0 is the anchor and max_k|k−k0|=Kspan, that score as a function of trial delay is Lipschitz at most 2π Kspan||r||||x||, so a delay-search grid of spacing h incurs at most π Kspan||r||||x||h error in the maximum. This is a computational precision charge, not a new external timing read. Only a declared threshold margin exceeding this plus capture/description error licenses match/no-match. Ordinary coherent or named-lag decisions cannot use this invariant maximization to recover an absolute delay.

## What simply improving timing cannot repair

Suppose the late task requires the true source amplitude at an uncalibrated data bin j (rather than the receiver voltage, which is a different task). Keep all certified effective pilot values and actual delay/phase fixed. At bin j take either source amplitude 3/5 with unknown complex channel gain 1/2 or amplitude 3/10 with gain 1, both allowed by the channel uncertainty set. The complete available raw vector is identical, including the data bin value 3/10 and the known pilots; perfect timing and scalar-phase tags are identical too. An independently certified threshold 9/20 with margin 1/10 distinguishes the two source truths. Thus any decoder on these observations must fail one world. The measurable failure condition is overlapping effective source×channel response sets for opposite target labels, conditional on the calibrated pilots and timing. An unobserved-bin component in the measurement nullspace is another such ambiguity. A better timing tag cannot remedy either; additional independent channel or source evidence is needed, if it is available. This is not a claim that a particular I/Q dataset has that ambiguity.

Run `python audit.py` for exact rational alias congruences and the gain product control, numerical checks of the far-alias distances and common midpoints, and three explicitly off-grid consistency-arc cases (including wraparound). Actual use would require independently certified effective pilots, uncertainty and label margins, and confirmation that the observed phase really follows a scalar-plus-linear slope across the selected bins. No physical capture, device, software host, training, or outward action was used.
