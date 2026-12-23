# Coherent aperture buys delay information through frequency spread, not carrier

## Experiment and charged resources

Two known candidate delays t_0,t_1 differ by δ. Each actual complex observation at legal integer bin k has mean a exp(iφ+2πikt), with its effective complex amplitude a specified by the chosen calibrated action. Its additive complex noise has independent N(0,σ²) real components; distinct paid samples have independent noise. A coherent frame shares one unknown scalar φ across its observations. There is no free phase/clock/nuisance label. In the main experiment the aperture spans [k_min,k_max] of width L>0, and E caps the **sum of squared chosen amplitude magnitudes** on every possible path, including any anchor samples. An action can choose banks of frequencies/amplitudes based on past observations, including repeats, under a finite hard horizon. The lower applies whatever calibrated frequencies in this aperture are actually available. The attaining comparison assumes the two endpoints can be observed in one coherent frame and jointly receive the exposures specified below. A frame setup, synchronization instrumentation, aperture width, numerical quantization and read count remain separate resource entries; this E is a mathematical squared-signal exposure, not measured joules. The test is minimax over t and the allowed φ; restrict to 0<|δ|≤1/(2L).

## Lower bound for all adaptive observations

Set k_c=(k_min+k_max)/2 and choose one simple nuisance pair between the hypotheses with φ_1−φ_0=−2π k_c δ. This is admissible, irrespective of how the policy eventually distributes its budget. For an observed sample with squared amplitude w the squared mean separation is
```
4w sin²(π(k−k_c)δ) ≤ 4w sin²(πLδ/2).
```
Given any prior transcript, the next action of a fixed policy has the same conditional rule in the two hypotheses. Its conditional Gaussian KL is the squared mean difference divided by 2σ². Thus the real-valued transcript, including choices, stopping and outputs, has KL at most 2E sin²(πLδ/2)/σ², by the conditional chain rule and cap. The action names or any decision `labels` reconstructed from the observations do not add extra independent evidence.

There is a stronger *finite exact testing lower bound* than conversion through KL. For one conditional action let v=||μ_1−μ_0||²/σ². Its log likelihood increment is N(±v/2,v); the components orthogonal to the mean difference have the same law under both hypotheses and can be supplied by independent simulation. The v's are selected predictably from prior simulated observations, and their pathwise sum is at most
```
V_max = 4E sin²(πLδ/2)/σ².
```
Simulate any finite adaptive experiment from a Brownian path with drift ±1/2 observed through deterministic time V_max and independent auxiliary randomness. At each selected action take the next increment of duration v to produce its log likelihood increment, and draw the common orthogonal coordinates independently, then reconstruct the Gaussian observation using the known pair of means. If v=0 there is only common randomness. Predictable increments at stopping times have the specified conditional law by independent increments and the strong Markov property (with independent simulator randomness included). The uninterrupted Brownian path contains no testing information beyond its endpoint: after conditioning on the endpoint the remaining bridge law is drift-independent. Equal-prior endpoint testing has minimum error Φ(−√V_max/2). Therefore the worst-case error of every adaptive controller on the original composite task is at least
```
Φ(−√E sin(πL|δ|/2)/σ).
```
The comparison gives the decoder a whole auxiliary path only to prove dominance; it does not grant free Brownian observations to the actual policy. It uses the hard exposure cap, not an expected cap, and the two simple nuisance values chosen at the beginning. It does not show endpoint nonadaptive optimality for the composite task at every finite signal strength.

## Fixed exposures and the correct local geometric cost

For fixed coherent exposures w_k, set E=Σw_k and take the mean-vector distance minimized over the relative scalar phase:
```
d_profile² = 2E − 2|Σ_k w_k exp(2π i k δ)|
            = 4π² E Var_w(k) δ² + O(E L⁴ δ⁴)
```
as L|δ|→0. Here Var_w uses the normalized weights. To obtain the expansion, center the frequencies by their weighted mean; the squared magnitude of the characteristic sum is the mean of cos(2π δ(k−k')) for independent weighted k,k', with second moment of their difference twice the variance. Taking the square root gives the stated remainder. Translating every frequency by the same amount only contributes an irrelevant scalar phase to the sum. For a single bin the variance and the profiled distance are identically zero, despite a large absolute carrier. On an interval the maximum variance L²/4 is attained by equal weights at the two endpoints (apply the variance bound from (k−k_min)(k_max−k)≥0). Equal endpoint exposure gives d_profile²=4E sin²(πLδ/2) throughout the chosen local range, and therefore saturates the simple-pair separation budget used in the lower bound.

## A fixed, phase-invariant test attaining the local minimax constant

Split E equally across the two available endpoints in a single frame. Align the two unit template vectors to have real nonnegative inner product cos(πLδ). Their normalized sum and difference are orthogonal. In those modes the observations can be written
```
U = √E cos(πLδ/2) exp(iφ') + Z_U,
V = ±√E sin(πL|δ|/2) exp(iφ') + Z_V,
```
where both Z's have independent real components of variance σ², the sign is the hypothesis, and φ' is an unknown gauge phase. Select by sign Re(conjugate(U)V), equivalently by which template has larger projection magnitude. The decision is invariant to rotating the whole frame. For this fixed allocation it is also minimax: mixing φ' uniformly in the two Gaussian templates yields a density increasing in the projection magnitude through the integral of exp(cos θ times its magnitude), which is strictly increasing on nonnegative arguments by the even-power series. Thus this rule is equal-prior Bayes for the mixing law. Its errors are phase-independent and symmetric across the two hypotheses (V changes sign), so its worst error equals that Bayes error.

Conditioning on U, and measuring angles relative to the true φ', the error is
```
E[ Φ(−(√E sin(πL|δ|/2)/σ) cos arg(U exp(−iφ'))) ].
```
On |Z_U|≤√E cos(πLδ/2)/2, the cosine is ≥√3/2, by tangent geometry of this disk around the common mode mean. The exact Rayleigh tail therefore gives the upper bound
```
Φ(−(√3/2)√E sin(πL|δ|/2)/σ)
 + exp(−E cos²(πLδ/2)/(8σ²)).
```
This and the all-policy lower match the exposure order σ² log(1/ε)/(Lδ)² for small target error ε in the stated local range (absolute constants; cap error at one if the display is loose). More sharply, as L|δ|→0 with E L²δ²/σ²→C>0, the common mode has diverging phase SNR and the signed difference mode has limiting SNR π√C/2, so the invariant error converges to Φ(−π√C/2) by bounded convergence. The adaptive lower has the same limit. Thus for fixed target error ε∈(0,1/2) the optimal local exposure constant is
```
E = (4/π²)[Φ⁻¹(1−ε)]² σ²/(L²δ²) · (1+o(1)).
```
No asymptotically optimal constant is claimed here if ε simultaneously vanishes. Subsequent finite digitization cannot beat the full-ticket lower. A suitably expanding clip range and quantization step o(σ) on each real endpoint component preserves the fixed-ε local limit: with probability tending to one the samples do not clip, and the resulting U,V perturbations vanish in noise units while the common-mode phase remains consistently estimated. Acquisition bit count and the analogue exposure proxy are still separate.

## Calibration labels and reset caveats

A coherent anchor is a real paid sample of this model; it uses amplitude exposure and, if outside an originally proposed band, increases the charged aperture. An independently measured absolute phase tag is different: under the simple pair its next conditional KL contributes an additional E_1[KL(Q_1(·|history)||Q_0(·|history))] term. A postprocessed label contributes none beyond its input data. A separately measured Gaussian calibration can be folded into the same Gaussian-time simulation if its conditional means/covariances meet those assumptions and its budget is counted; an arbitrary label cannot silently be exchanged for zero exposure or bounded by the aperture expression. A genuinely known phase can make a lone high carrier informative, precisely because it eliminates the admissible nuisance pair used above. No implication follows for an experiment with a free independent clock.

If every singleton ticket instead resets to a fresh unlogged uniform scalar phase, the marginal law of that ticket is independent of t even when a different frequency is chosen adaptively; the full law remains independent by induction. This is also a valid nuisance-mixture lower bound for unknown resets. Bundling coherent endpoints avoids that failure; clipping, correlations, frame transitions or non-Gaussian noise require a different certificate. Repeats in this Gaussian model have fresh noise and consume exposure; unlike an adversarial latched replay they can add information.

Run `python audit.py` for deterministic numerical profile/variance fixtures, translated carrier checks, endpoint-distance saturation, and quadrature of the exact conditional-error formula approaching the proved common limit. No real energy consumption, I/Q data, sensor hardware, training, model inference, or outward action was measured or performed.
