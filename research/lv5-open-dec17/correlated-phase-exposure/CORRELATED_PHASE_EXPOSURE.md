# How partial phase coherence changes weak-exposure information

Each independently restartable **episode** consists of n paid time-indexed bundles with two calibrated endpoint observations per bundle. Normalize complex Gaussian additive noise to independent real N(0,1) components. In bundle f the noiseless amplitudes are √a_f exp(iΦ_f) and √b_f exp(i(Φ_f+θ)); θ is the endpoint angle for one of two nearby lag hypotheses. The known latent phase law is the same under either hypothesis and invariant to adding one common uniform phase to every Φ_f; it may otherwise correlate the phases arbitrarily. No Φ_f, phase monitor, truth label or independent end-to-end calibration is supplied to the decoder. Exposure allocation is fixed for this theorem, not an allocation that can depend on the noisy within-episode transcript. A_f and B_f are written a_f,b_f below; set A=Σa_f, B=Σb_f, S=A+B. These are squared amplitudes in Gaussian noise units, not physical energy. Define Γ_fg=E exp(i(Φ_f−Φ_g)), η=|sin((θ_1−θ_0)/2)|, and
```
Q = Σ_fg a_f b_g |Γ_fg|².
```

## Exact weak-exposure term with a uniform remainder

For S below an absolute constant, uniformly in number of bundles, phase dependence, both allocations, and angle gap,
```
KL(P_θ0 || P_θ1) = η² [ Q + O(S Q + S² A B) ].
```
Thus it is the sum of **squared pair coherence** that governs the first nonzero Gaussian weak-exposure term, not the number of rows or the absolute carrier. The expression is an additive expansion; if Q is tiny, the leading term need not dominate its remainder.

**Proof.** Let g be the standard complex Gaussian carrier (variance one per real coordinate), M_θ the latent noiseless vector with squared norm S and C_θ=E[M_θ M_θ*]. Common phase averaging gives ℓ_θ=dP_θ/dg=e^(−S/2) E I0(|M_θ* z|), so ℓ_θ≥exp(−S/2). Put ΔC=C_θ0−C_θ1 and q(z)=z*ΔC z/4. Its trace is zero. Conditional on latent phases, the two endpoint projections U,V of z are independent circular Gaussians with real-component variances A,B, respectively. In these units, | |U+exp(−iθ0)V|²−|U+exp(−iθ1)V|² | ≤4η |UV|, and either squared modulus is ≤2(|U|²+|V|²). For F(u)=I0(√u), the positive power series gives F'(u)=1/4+O(u exp(u/4)) and F(u)≤exp(u/4). Applying the fundamental theorem of calculus, and then Minkowski over the latent law, gives for any fixed p up to four
```
||ℓ_θ−1||_p ≤ C_p S,
||ℓ_θ0−ℓ_θ1−q||_p ≤ C_p S√(AB)η.
```
Indeed all contributing moments are two-Gaussian moments after conditioning on Φ, multiplied by a polynomial and exp(C S times squared *normalized* projection lengths); they are uniformly finite for S sufficiently small, independent of ambient dimension. The factor exp(−S/2) minus one contributes another O(S) times the quadratic difference. Cases A=0 or B=0 have zero cross signal and, by common phase symmetry, identical laws.

The quadratic term is exactly orthogonal in L²(g) to the remainder R=ℓ_θ0−ℓ_θ1−q. Under the native Gaussian mixture E_θ zz*=2I+C_θ. Hence E_g[q(ℓ_θ0−ℓ_θ1)]=Tr(ΔC²)/4=E_g q². Also ||q||_4≤C||q||_2 by diagonalizing the centered Hermitian quadratic and using fourth moments of independent centered exponential variables. The KL Taylor coefficient multiplying (ℓ_θ0−ℓ_θ1)² against g is the integral of (1−t)/[(1−t)ℓ_θ1+tℓ_θ0] for t∈[0,1]. Compared with 1/2 its contribution is bounded by C S ||ℓ_θ0−ℓ_θ1||_4² via Cauchy–Schwarz and the likelihood floor. Therefore
```
KL = Tr(ΔC²)/8 + O(S Tr(ΔC²) + S² AB η²).
```
The same-endpoint covariance entries cancel. The two conjugate cross blocks give Tr(ΔC²)=8η²Q, proving the formula.

## Oscillator interpolation and a streamable measured score

For a stationary phase-increment model with Γ_fg=ρ^|f−g|, 0≤ρ≤1, balance each equal-exposure bundle a_f=b_f=e/2. Such Γ arises from independent centered phase increments of real first trigonometric moment ρ and an initial uniform phase. Then
```
Q = e²/4 · [n + 2 Σ_{j=1}^{n−1} (n−j)ρ^(2j)]
  = Θ(e² n · min(n,1/(1−ρ²))).
```
The upper estimate sums a geometric series or n terms; for the lower retain j up to a constant times min(n,1/(1−ρ²)) so n−j stays a constant fraction of n and ρ^(2j) is bounded below (the j=0 term handles the very short case). This interpolates Q=S²/4 under coherence and Q=S²/(4n) under independent resets. With coherence window H=min(n,1/(1−ρ²)), the relative error guarantee afforded by the displayed universal KL remainder is O(S+S²n/H). If that expression is not small, do not claim accuracy from the leading term alone. Exact independent reset models can have sharper factorized bounds beyond this sufficient regime.

A matched complex score is
```
J = Σ_fg √(a_f b_g) Γ_fg conjugate(Y_f0) Y_g1.
```
Its mean under θ is Q exp(iθ). To bound complex variance, write J=Y_0* M Y_1 with Frobenius norm squared ||M||_F²=Q. Conditionally on the phases the bilinear noise variance is 4Q and the two linear noise variances sum to at most 2SQ. The squared magnitude of the conditional signal term is ≤AB||M||_op²≤ABQ, so Var(J)≤Q(4+2S+AB). The signed imaginary component after rotation by the hypothesis midpoint has opposite means ±ηQ (orient sign appropriately along the chosen shorter angle gap). This yields error bounded by a constant from Θ(1/(η²Q)) fresh independent episodes by averaging, and error at most ε with O(log(1/ε)/(η²Q)) by independent blocks and majority, for Q>0. When S²AB≲Q the KL bound gives the same order of episode lower bound by data processing. Episodes, not rows from one correlated latent trajectory, are the independent samples in this statement. Each episode costs 2n endpoint reads and exposure S.

The exponentially weighted score can be streamed. Put u_f=√a_f Y_f0 and v_f=√b_f Y_f1. Before f, maintain U=Σ_{j<f}ρ^(f−j)u_j and V analogously. Add conjugate(u_f)v_f+conjugate(U)v_f+conjugate(u_f)V to J, then update U←ρ(U+u_f), V←ρ(V+v_f). This requires two complex running sums plus one complex accumulator and no saved frame sequence. For a finite register budget, if observed magnitudes are bounded by M (or a clipped run is separately flagged), let R0=√(max_f(a_f+b_f))M and G=Σ_{j=0}^{n−1}ρ^j. Exact running sums have magnitude ≤R0G, with |J|≤nR0²(1+2G). If each running-sum update has complex rounding error ≤q, its accumulated error is ≤Gq. Rounding J at each update to error ≤q_J adds altogether at most n(2R0Gq+q_J) to the final statistic, under exact current weighted samples and predeclared multipliers. The six scalar registers need logarithmically many grid levels in their respective ranges divided by q or q_J; ADC and multiplier rounding must also enter the error budget if used. This is a constructive control-memory cost, not a lower bound against arbitrary algorithms. Gaussian clipping is not a noiseless assumption: a union bound gives clipping risk ≤2n exp(−(M−√(max e_f))²/2) for M above the peak noiseless amplitude. Charge or report this risk and choose the rounding effect smaller than the intended score margin before invoking the unquantized analysis.

## Pair coherence alone is not a full-law invariant

Use just one low endpoint in frame 1 and one high endpoint in frame 2, with positive squared amplitudes a,b. Compare independent uniform frame phases against a common uniform phase plus relative sign ±1 chosen fairly in frame 2. Both laws have the identical Γ=I and Q=0. In the independent-reset case the whole observed law is independent of θ. In the sign-related case
```
E[(conjugate(Y_10) Y_21)²] = ab exp(2iθ)
```
because circular noise has zero second nonconjugate moment and the latent sign squares to one. Thus the observations retain a second harmonic and distinguish θ modulo π despite zero first pair coherence. For example, the exact Gaussian-carrier product expectation in the sign model is the mean of I0(|a+b exp(iω)|) and I0(|a−b exp(iω)|), where ω=θ_1−θ_0. Subtracting twice this kernel from twice its zero-angle version gives squared carrier L² distance with leading term (ab)² sin²ω/8 for weak a+b. This follows from the positive I0 series: the linear term in its squared argument cancels under the sign average, and the quadratic term retains cos²ω. It lies at fourth rather than second order in total exposure. Do not infer impossibility from Q=0 or apply a pair-only rule outside its stated weak leading-order regime.

Run `python audit.py` for exact finite sign-increment correlations, covariance norm identities, dense/streaming and rounded-register checks, and a rational truncated-series check of the fourth-order control. Any real analogue would require independent calibration of the effective pilots and the assumed phase-root/correlation law; neither shared coherence nor independent episodes are asserted about an actual acquisition. No real I/Q, device, host, training, physical exposure, or outside action was used.
